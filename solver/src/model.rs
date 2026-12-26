//! 候補 softmax の整数ミキシングモデル。出力は整数演算だけで決まる。
//! LeanProofs/Decoder.lean に同じ計算の写しがあるので、変えるときは両方を直す。
use crate::board::ORDER;

const FEATS: [u32; 12] = [15, 14, 21, 10, 18, 4, 7, 13, 5, 20, 8, 0];
/// 重みの入力数: 特徴ごとに 2 個 + 定数
const NF: usize = FEATS.len() * 2 + 1;
const TBITS: u32 = 22;
const LIMIT: u32 = 6;
const APM_RATE: u32 = 13;
/// 重み組の数 (列*8+段)
const SETS: usize = 64;

// ---------------------------------------------------------------- 特徴

/// 規則で決まらない判断の局面
pub struct D {
    pub cur: u64,
    pub mask: u64,
    /// 自分の脅威マス (まだ置けないマスを含む)
    pub own: u64,
    /// 相手の脅威マス
    pub opp: u64,
    /// 相手の直前の列
    pub last: u64,
    /// 親の判断の列
    pub par: u64,
    pub h: [u32; 7],
}

fn mix64(a: u64, b: u64) -> u64 {
    let mut x = (a ^ b.rotate_left(29)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    x ^= x >> 31;
    x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x ^ (x >> 29)
}

/// マスの状態: 0=空, 1=自分, 2=相手, 3=盤外
fn cell(d: &D, col: i32, row: i32) -> u64 {
    if !(0..7).contains(&col) || !(0..6).contains(&row) {
        return 3;
    }
    let b = 1u64 << (col * 7 + row);
    if d.mask & b == 0 {
        0
    } else if d.cur & b != 0 {
        1
    } else {
        2
    }
}

/// 距離 dist の 8 方向のマス
fn around(d: &D, col: i32, row: i32, dist: i32) -> u64 {
    const DIRS: [(i32, i32); 8] =
        [(-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)];
    DIRS.iter().fold(0, |a, &(x, y)| a * 4 + cell(d, col + x * dist, row + y * dist))
}

/// 各列の着手可能マスから k 段上が x に含まれる列 (7 ビット)
fn above(d: &D, x: u64, k: u32) -> u64 {
    (0..7).fold(0, |a, c| {
        let row = d.h[c] + k;
        let hit = d.h[c] < 6 && row < 6 && x >> (c as u32 * 7 + row) & 1 != 0;
        a | (hit as u64) << c
    })
}

/// 各列の、次に置くマス以上で最下の x の段: 0=なし, 1=偶数段, 2=奇数段
fn low(d: &D, x: u64) -> u64 {
    (0..7).fold(0, |a, k| {
        let r = ((x >> (k as u32 * 7 + d.h[k])) << d.h[k]) & 0x3F;
        a * 3 + if r == 0 { 0 } else { 1 + (r.trailing_zeros() & 1) as u64 }
    })
}

/// 候補の列に依らない値
struct Shared {
    heights: u64,
    above: [u64; 4],
    low: u64,
}

impl Shared {
    fn new(d: &D) -> Shared {
        Shared {
            heights: d.h.iter().fold(0, |a, &h| a * 8 + h as u64),
            above: [above(d, d.opp, 1), above(d, d.own, 1), above(d, d.opp, 2), above(d, d.own, 2)],
            low: mix64(low(d, d.own), low(d, d.opp)),
        }
    }
}

fn feature(d: &D, s: &Shared, c: usize, id: u32) -> u64 {
    let col = c as i32;
    let h = d.h[c];
    let row = h as i32;
    let rel = |x: u64| (x >> (c as u32 * 7 + h)) & ((1u64 << (6 - h)) - 1);
    let base = || s.above.iter().enumerate().fold(0, |a, (i, &m)| a | (m >> c & 1) << i);
    let same = (c as u64 == d.last) as u64;
    let c = c as u64;
    match id {
        0 => c,
        4 => (rel(d.own) << 6 | rel(d.opp)) * 8 + h as u64,
        5 => around(d, col, row, 1),
        7 => s.heights * 8 + c,
        8 => (d.last * 8 + d.par) * 8 + c,
        10 => mix64(d.own, d.opp) * 8 + c,
        13 => {
            let lo = (col - 1).max(0) * 7;
            let m = (1u64 << ((col.min(5) + 2) * 7 - lo)) - 1;
            mix64((d.cur >> lo) & m, (d.mask >> lo) & m) * 8 + c
        }
        14 => mix64(mix64(s.heights, d.own), d.opp) * 8 + c,
        15 => (around(d, col, row, 1) << 5) | base() << 1 | same,
        18 => s.low * 64 + c * 8 + h as u64,
        20 => mix64(mix64(s.heights, d.own), d.opp) * 64 + d.last * 8 + c,
        21 => mix64(around(d, col, row, 1), around(d, col, row, 2)),
        _ => unreachable!("未定義の特徴"),
    }
}

// ---------------------------------------------------------------- モデル

/// 整数の squash (lpaq)。入力は 8 ビット小数の logit、出力は 12 ビット確率。
fn squash(d: i32) -> i32 {
    const T: [i32; 33] = [
        1, 2, 3, 6, 10, 16, 27, 45, 73, 120, 194, 310, 488, 747, 1101, 1546, 2047, 2549, 2994,
        3348, 3607, 3785, 3901, 3975, 4022, 4050, 4068, 4079, 4085, 4089, 4092, 4093, 4094,
    ];
    if d > 2047 {
        return 4095;
    }
    if d < -2047 {
        return 0;
    }
    let w = d & 127;
    let i = ((d >> 7) + 16) as usize;
    (T[i] * (128 - w) + T[i + 1] * w + 64) >> 7
}

/// 1 判断ぶんの予測。update に渡す。
#[derive(Default)]
pub struct Pred {
    pub m: usize,
    /// 候補の列
    pub cand: [usize; 7],
    /// 範囲符号に渡す頻度 (合計 ≤ 2^16)
    pub freq: [u32; 7],
    pub total: u32,
    set: [usize; 7],
    p: [i32; 7],
    apm: [(usize, i32); 7],
    idx: [[usize; FEATS.len()]; 7],
    x: [[i32; NF]; 7],
}

pub struct Model {
    stretch: [i32; 4096],
    exp: [u64; 256],
    /// 上位 22 ビットが確率、下位 10 ビットが回数
    tab: Vec<u32>,
    w: Vec<i64>,
    apm: Vec<i32>,
    /// 更新した判断の数
    pub n: i64,
}

impl Model {
    pub fn new() -> Model {
        let mut stretch = [2047; 4096];
        let mut pi = 0;
        for x in -2047..=2047 {
            let v = squash(x);
            while pi <= v {
                stretch[pi as usize] = x;
                pi += 1;
            }
        }
        // 2^(i/256) を整数の繰り返し乗算で作る (Q30)
        let mut exp = [1u64 << 30; 256];
        for i in 1..256 {
            exp[i] = (exp[i - 1] * 4_306_612_134) >> 32;
        }
        Model {
            stretch,
            exp,
            tab: vec![1u32 << 31; FEATS.len() << TBITS],
            w: vec![1i64 << 14; SETS * NF],
            apm: (0..7 * 8 * 2).flat_map(|_| (0..33).map(|i| squash((i - 16) * 128) * 16)).collect(),
            n: 0,
        }
    }

    pub fn predict(&self, d: &D, q: &mut Pred) {
        let s = Shared::new(d);
        q.m = 0;
        for &c in &ORDER {
            if d.h[c] < 6 {
                q.cand[q.m] = c;
                q.m += 1;
            }
        }
        let m = q.m;
        let mut dot = [0i64; 7];
        for j in 0..m {
            let c = q.cand[j];
            q.set[j] = c * 8 + d.h[c] as usize;
            for (i, &f) in FEATS.iter().enumerate() {
                let v = feature(d, &s, c, f);
                let k = (i << TBITS) | (mix64(v, f as u64) >> (64 - TBITS)) as usize;
                let p = (self.tab[k] >> 20) as usize;
                q.idx[j][i] = k;
                q.x[j][2 * i] = self.stretch[p];
                q.x[j][2 * i + 1] = (p as i32 - 2048) >> 1;
            }
            q.x[j][NF - 1] = 256;
            let w = &self.w[q.set[j] * NF..][..NF];
            let sum: i64 = w.iter().zip(&q.x[j]).map(|(&w, &x)| w * x as i64).sum();
            dot[j] = (sum >> 16).clamp(-4096, 4096);
        }
        let top = dot[..m].iter().max().unwrap() >> 8;
        let mut e = [0u64; 7];
        for j in 0..m {
            let sh = (top - (dot[j] >> 8)).min(40) as u32;
            e[j] = (self.exp[(dot[j] & 255) as usize] >> sh).max(1 << 6);
        }
        let sum: u64 = e[..m].iter().sum();
        q.total = 0;
        for j in 0..m {
            let c = q.cand[j];
            let p = ((e[j] * 4096 / sum) as i32).clamp(1, 4095);
            let st = self.stretch[p as usize] + 2048;
            let ctx = q.set[j] * 2 + (c as u64 == d.last) as usize;
            let (k, f) = (ctx * 33 + (st >> 7) as usize, st & 127);
            let a = (self.apm[k] * (128 - f) + self.apm[k + 1] * f) >> 11;
            q.p[j] = p;
            q.apm[j] = (k, f);
            let raw = (a + 3 * p).max(4) as u32;
            // 合計を 2^16 以下にする: 7 * (16380 >> 1) = 57330
            q.freq[j] = (raw >> 1).max(2);
            q.total += q.freq[j];
        }
    }

    /// 正解は候補の a 番目。
    pub fn update(&mut self, q: &Pred, a: usize) {
        let lr = 16 + 32 * 4096 / (self.n + 4096);
        for j in 0..q.m {
            let y = j == a;
            let err = (if y { 4096 } else { 0 }) - q.p[j] as i64;
            let w = &mut self.w[q.set[j] * NF..][..NF];
            for (w, &x) in w.iter_mut().zip(&q.x[j]) {
                *w += (x as i64 * err * lr + 0x8000) >> 16;
            }
            for &k in &q.idx[j] {
                let e = self.tab[k];
                let n = e & 1023;
                let p = (e >> 10) as i64;
                let target = if y { (1i64 << 22) - 1 } else { 0 };
                let p = p + (target - p) * 2 / (2 * n as i64 + 3);
                self.tab[k] = (p as u32) << 10 | if n < LIMIT { n + 1 } else { n };
            }
            let (k, f) = q.apm[j];
            let g = if y { 4095 * 16 } else { 0 };
            self.apm[k] += ((g - self.apm[k]) * (128 - f)) >> APM_RATE;
            self.apm[k + 1] += ((g - self.apm[k + 1]) * f) >> APM_RATE;
        }
        self.n += 1;
    }
}
