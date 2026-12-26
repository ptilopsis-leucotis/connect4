//! 勝ちまでの手数を求める探索。手数は手番側の着手数で数える (即勝ちなら 1)。
//!   win_in(p, d):  手番側が d 手以内に強制勝ちできる
//!   lose_in(q, d): 手番側が負け、相手 (勝つ側) が d 手以内に勝つ
//! 置換表は win_in だけに使い、局面ごとに勝ちまでの手数 n の範囲 lb ≤ n ≤ ub を持つ。
//! 左右反転で手数は変わらないので、反転の小さい方のキーで引く。
use crate::board::*;

const UNKNOWN: u32 = 31;

pub struct Dtw {
    pub g: Geo,
    tt: Vec<u64>,
    tt_shift: u32,
}

impl Dtw {
    pub fn new(g: Geo, tt_bits: u32) -> Dtw {
        Dtw { g, tt: vec![0u64; 1usize << tt_bits], tt_shift: 64 - tt_bits }
    }

    /// 0 は空きスロット用に避ける。
    fn tkey(&self, p: &Pos) -> u64 {
        p.canon_key(&self.g) + 1
    }

    fn idx(&self, k: u64) -> usize {
        (k.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> self.tt_shift) as usize
    }

    /// (lb, ub)。表になければ (0, UNKNOWN)。
    fn probe(&self, k: u64) -> (u32, u32) {
        let e = self.tt[self.idx(k)];
        if e != 0 && (e >> 10) == k {
            (((e >> 5) & 31) as u32, (e & 31) as u32)
        } else {
            (0, UNKNOWN)
        }
    }

    fn store(&mut self, k: u64, lb: u32, ub: u32) {
        let i = self.idx(k);
        self.tt[i] = (k << 10) | ((lb as u64) << 5) | ub as u64;
    }

    /// 候補手を (着手側の脅威数の多い順, 中央優先) に並べる。
    fn ordered(&self, p: &Pos, cand: u64) -> ([Pos; 16], usize) {
        let g = &self.g;
        let mut mv = [*p; 16];
        let mut sc = [0u32; 16];
        let mut n = 0;
        for c in ORDER.map(|c| c as u32) {
            if cand & g.col_mask(c) != 0 {
                let child = p.play_col(g, c);
                let s = winning_position(g, child.cur ^ child.mask, child.mask).count_ones();
                let mut i = n;
                while i > 0 && sc[i - 1] < s {
                    mv[i] = mv[i - 1];
                    sc[i] = sc[i - 1];
                    i -= 1;
                }
                mv[i] = child;
                sc[i] = s;
                n += 1;
            }
        }
        (mv, n)
    }

    pub fn win_in(&mut self, p: Pos, d: u32) -> bool {
        if d == 0 {
            return false;
        }
        let g = self.g;
        let poss = p.possible(&g);
        if poss == 0 {
            return false;
        }
        if winning_position(&g, p.cur, p.mask) & poss != 0 {
            return true;
        }
        if d == 1 {
            return false;
        }
        let opp = winning_position(&g, p.cur ^ p.mask, p.mask);
        let forced = opp & poss;
        let cand = if forced != 0 {
            if forced & (forced - 1) != 0 {
                return false;
            }
            forced
        } else {
            poss
        } & !(opp >> 1);
        if cand == 0 {
            return false;
        }
        let k = self.tkey(&p);
        let (lb, ub) = self.probe(k);
        if ub <= d {
            return true;
        }
        if lb > d {
            return false;
        }
        let (mv, n) = self.ordered(&p, cand);
        let mut res = false;
        for &child in &mv[..n] {
            if self.lose_in(child, d - 1) {
                res = true;
                break;
            }
        }
        // 再帰中に同じスロットが書き換わりうるので読み直してから更新する
        let (lb, ub) = self.probe(k);
        if res {
            self.store(k, lb, ub.min(d));
        } else {
            self.store(k, lb.max(d + 1), ub);
        }
        res
    }

    pub fn lose_in(&mut self, q: Pos, d: u32) -> bool {
        if d == 0 {
            return false;
        }
        let g = self.g;
        let poss = q.possible(&g);
        if poss == 0 {
            return false;
        }
        if winning_position(&g, q.cur, q.mask) & poss != 0 {
            return false;
        }
        // 勝つ側の脅威。止めきれない・脅威の真下に打つ手は、勝つ側の即勝ち (1 手) になる
        let opp = winning_position(&g, q.cur ^ q.mask, q.mask);
        let forced = opp & poss;
        let cand = if forced != 0 {
            if forced & (forced - 1) != 0 {
                return true;
            }
            forced
        } else {
            poss
        } & !(opp >> 1);
        if cand == 0 {
            return true;
        }
        let (mv, n) = self.ordered(&q, cand);
        for &child in &mv[..n] {
            if !self.win_in(child, d) {
                return false;
            }
        }
        true
    }

    /// 勝ちまでの最小の手数。勝てなければ None。
    pub fn dtw(&mut self, p: Pos) -> Option<u32> {
        let g = self.g;
        let maxd = (g.w * g.h - p.moves + 1) / 2;
        if !self.win_in(p, maxd) {
            return None;
        }
        let (lb, ub) = self.probe(self.tkey(&p));
        let mut lo = lb.max(1);
        let mut hi = ub.min(maxd);
        while lo < hi {
            let mid = (lo + hi) / 2;
            if self.win_in(p, mid) {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        Some(lo)
    }
}
