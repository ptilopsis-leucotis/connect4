//! 「最短で勝つ手、同じなら分岐が少ない手、それでも同じなら中央寄りの手」で先手の手を1つに決める。
//! 分岐数 = 相手の合法な応手のうち、応手の後にこちらの即勝ちがないものの数。
use crate::board::lean as lm;
use crate::board::{Geo, Pos, ORDER};
use crate::dtw::Dtw;

pub struct Best {
    d: Dtw,
}

impl Best {
    pub fn new(g: Geo, tt_bits: u32) -> Best {
        Best { d: Dtw::new(g, tt_bits) }
    }

    fn branches(&self, q: &Pos) -> u32 {
        let g = &self.d.g;
        (0..g.w)
            .filter(|&r| lm::legal(g, q, r) && !lm::has_win(g, &lm::play(g, q, r)))
            .count() as u32
    }

    /// 即勝ちがない W 局面の手を返す。
    pub fn choose(&mut self, p: &Pos) -> Result<u32, String> {
        let g = self.d.g;
        let n = self.d.dtw(*p).ok_or("勝ちでない W 局面")?;
        let mut best: Option<(u32, u32)> = None; // (分岐数, 列)
        for c in ORDER.map(|c| c as u32) {
            if !lm::legal(&g, p, c) {
                continue;
            }
            let q = lm::play(&g, p, c);
            if !self.d.lose_in(q, n - 1) {
                continue;
            }
            let b = self.branches(&q);
            if best.map_or(true, |(bb, _)| b < bb) {
                best = Some((b, c));
            }
        }
        best.map(|(_, c)| c).ok_or_else(|| "最短の勝ち手が見つからない".into())
    }
}
