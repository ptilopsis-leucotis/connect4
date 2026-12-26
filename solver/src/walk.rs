//! 後手の全応手をたどり、先手の手を決めながら範囲符号化する。
//! たどる順 (LeanProofs/Checker.lean の検査器と同じ):
//!   W: 表にあれば何もしない。なければ手を決め、即勝ちでなければ子の L をたどり、表に入れる。
//!   L: 表にあれば何もしない。なければ全合法手を列の昇順にたどり、表に入れる。
//! 左右反転の局面は同じものとして扱う。
use crate::best::Best;
use crate::board::lean as lm;
use crate::board::{winning_position, Geo, Pos, ORDER};
use crate::coder::Encoder;
use crate::model::{Model, Pred, D};
use std::collections::HashSet;

pub struct Walker {
    g: Geo,
    best: Best,
    model: Model,
    pred: Pred,
    enc: Encoder,
    seen: HashSet<(u64, bool)>,
    /// 判断の数
    decisions: usize,
}

impl Walker {
    pub fn new(g: Geo, tt_bits: u32) -> Walker {
        Walker {
            g,
            best: Best::new(g, tt_bits),
            model: Model::new(),
            pred: Pred::default(),
            enc: Encoder::new(),
            seen: HashSet::new(),
            decisions: 0,
        }
    }

    /// 初手が中央の局面からたどり、符号列を返す。
    pub fn run(mut self) -> Result<Vec<u8>, String> {
        let root = lm::play(&self.g, &Pos::empty(), 3);
        self.l(root, 3)?;
        println!("判断={} 符号化={} 局面={}", self.decisions, self.model.n, self.seen.len());
        Ok(self.enc.finish())
    }

    /// 即勝ち → 相手の即勝ちを止める (ここまでは符号化しない) → 最善手を符号化
    fn choose(&mut self, p: &Pos, last: u32, par: u32) -> Result<u32, String> {
        let g = self.g;
        self.decisions += 1;
        let poss = p.possible(&g);
        let own = winning_position(&g, p.cur, p.mask);
        let opp = winning_position(&g, p.cur ^ p.mask, p.mask);
        let wins = own & poss;
        let must = if wins != 0 { wins } else { opp & poss };
        if must != 0 {
            let c = ORDER.iter().find(|&&c| must & g.col_mask(c as u32) != 0).unwrap();
            return Ok(*c as u32);
        }
        let c = self.best.choose(p)?;
        let mut h = [0; 7];
        for (i, h) in h.iter_mut().enumerate() {
            *h = (p.mask & g.col_mask(i as u32)).count_ones();
        }
        let d = D { cur: p.cur, mask: p.mask, own, opp, last: last as u64, par: par as u64, h };
        self.model.predict(&d, &mut self.pred);
        let q = &self.pred;
        let a = q.cand[..q.m].iter().position(|&x| x == c as usize).ok_or("合法でない手")?;
        self.enc.encode(&q.freq[..q.m], q.total, a);
        self.model.update(q, a);
        Ok(c)
    }

    /// last = 相手の直前の列
    fn w(&mut self, p: Pos, last: u32, par: u32) -> Result<(), String> {
        let key = (p.canon_key(&self.g), true);
        if self.seen.contains(&key) {
            return Ok(());
        }
        let c = self.choose(&p, last, par)?;
        if !lm::move_wins(&self.g, &p, c) {
            self.l(lm::play(&self.g, &p, c), c)?;
        }
        self.seen.insert(key);
        Ok(())
    }

    /// par = この局面に至った自分の列
    fn l(&mut self, q: Pos, par: u32) -> Result<(), String> {
        let key = (q.canon_key(&self.g), false);
        if self.seen.contains(&key) {
            return Ok(());
        }
        for c in 0..self.g.w {
            if lm::legal(&self.g, &q, c) {
                self.w(lm::play(&self.g, &q, c), c, par)?;
            }
        }
        self.seen.insert(key);
        Ok(())
    }
}
