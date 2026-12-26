//! Connect Four の盤面。
//! ビットボード: 列ごとに h+1 ビット (最上段は番兵)。
//! 手番側の石 `cur`、全石 `mask`。`key = cur + mask` が局面を一意に表す。
//! 前半は探索用の高速な処理、`lean` モジュールは Lean の定義の写し。

pub const MAX_BITS: u32 = 56;

/// 列を中央寄りに並べた順 (探索の順、即勝ちの選び方、候補の番号の順)
pub const ORDER: [usize; 7] = [3, 2, 4, 1, 5, 0, 6];

#[derive(Clone, Copy, Debug)]
pub struct Geo {
    pub w: u32,
    pub h: u32,
    pub bottom: u64,
    pub board: u64,
}

impl Geo {
    pub fn new(w: u32, h: u32) -> Geo {
        assert!(w >= 2 && h >= 2 && w <= 15, "w,h out of range");
        assert!(w * (h + 1) <= MAX_BITS, "board too large for bitboard");
        assert!(3 * (h + 2) < 64);
        let mut bottom = 0u64;
        for c in 0..w {
            bottom |= 1u64 << (c * (h + 1));
        }
        Geo { w, h, bottom, board: bottom * ((1u64 << h) - 1) }
    }
    pub fn col_mask(&self, c: u32) -> u64 {
        ((1u64 << self.h) - 1) << (c * (self.h + 1))
    }
    pub fn bottom_col(&self, c: u32) -> u64 {
        1u64 << (c * (self.h + 1))
    }
    /// 左右反転
    pub fn mirror(&self, x: u64) -> u64 {
        let cm = (1u64 << (self.h + 1)) - 1;
        let mut r = 0u64;
        for c in 0..self.w {
            r |= ((x >> (c * (self.h + 1))) & cm) << ((self.w - 1 - c) * (self.h + 1));
        }
        r
    }
}

/// `p` の石に対し、あと1手で4連になる空きマス(盤内)の集合。
pub fn winning_position(g: &Geo, p: u64, mask: u64) -> u64 {
    let h = g.h;
    // 縦
    let mut r = (p << 1) & (p << 2) & (p << 3);
    // 横 (シフト h+1)、斜め (h)、斜め (h+2)
    for s in [h + 1, h, h + 2] {
        let mut q = (p << s) & (p << (2 * s));
        r |= q & (p << (3 * s));
        r |= q & (p >> s);
        q = (p >> s) & (p >> (2 * s));
        r |= q & (p << s);
        r |= q & (p >> (3 * s));
    }
    r & (g.board ^ mask)
}

#[derive(Clone, Copy, Debug)]
pub struct Pos {
    pub cur: u64,
    pub mask: u64,
    pub moves: u32,
}

impl Pos {
    pub fn empty() -> Pos {
        Pos { cur: 0, mask: 0, moves: 0 }
    }
    /// 各列で次に置けるマス
    pub fn possible(&self, g: &Geo) -> u64 {
        (self.mask + g.bottom) & g.board
    }
    pub fn play_col(&self, g: &Geo, c: u32) -> Pos {
        let nm = self.mask | (self.mask + g.bottom_col(c));
        Pos { cur: self.cur ^ self.mask, mask: nm, moves: self.moves + 1 }
    }
    pub fn key(&self) -> u64 {
        self.cur + self.mask
    }
    /// 左右反転の小さい方のキー
    pub fn canon_key(&self, g: &Geo) -> u64 {
        self.key().min(g.mirror(self.cur) + g.mirror(self.mask))
    }
}

/// Lean の Spec.lean と同じ定義の Rust 写し。
/// 符号列の意味を Lean と一致させるため、証明データの生成はここを基準にする。
/// 上の高速な処理とは意図的に共通化しない。
pub mod lean {
    use super::{Geo, Pos};

    pub fn cell(g: &Geo, mask: u64, c: u32) -> u64 {
        (mask + g.bottom_col(c)) & g.col_mask(c)
    }
    pub fn legal(g: &Geo, p: &Pos, c: u32) -> bool {
        c < g.w && cell(g, p.mask, c) != 0
    }
    fn al(x: u64, d: u32) -> bool {
        let m = x & (x >> d);
        (m & (m >> (2 * d))) != 0
    }
    pub fn line4(g: &Geo, x: u64) -> bool {
        al(x, 1) || al(x, g.h) || al(x, g.h + 1) || al(x, g.h + 2)
    }
    pub fn move_wins(g: &Geo, p: &Pos, c: u32) -> bool {
        legal(g, p, c) && line4(g, p.cur | cell(g, p.mask, c))
    }
    pub fn play(g: &Geo, p: &Pos, c: u32) -> Pos {
        Pos { cur: p.cur ^ p.mask, mask: p.mask | cell(g, p.mask, c), moves: p.moves + 1 }
    }
    /// 即勝ちがあるか
    pub fn has_win(g: &Geo, p: &Pos) -> bool {
        (0..g.w).any(|c| move_wins(g, p, c))
    }
}
