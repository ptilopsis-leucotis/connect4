//! 整数だけで動く範囲符号器 (LZMA 系の桁上がり処理)。
const TOP: u32 = 1 << 24;

pub struct Encoder {
    low: u64,
    range: u32,
    cache: u8,
    cache_size: u64,
    out: Vec<u8>,
}

impl Encoder {
    pub fn new() -> Self {
        Encoder { low: 0, range: 0xFFFF_FFFF, cache: 0, cache_size: 1, out: Vec::new() }
    }

    /// 記号 s を頻度 freq(合計 total, total ≤ 2^16)で符号化する。
    pub fn encode(&mut self, freq: &[u32], total: u32, s: usize) {
        let r = self.range / total;
        let cum: u32 = freq[..s].iter().sum();
        self.low += (r as u64) * (cum as u64);
        self.range = r * freq[s];
        while self.range < TOP {
            self.range <<= 8;
            self.shift_low();
        }
    }

    fn shift_low(&mut self) {
        if (self.low as u32) < 0xFF00_0000 || (self.low >> 32) != 0 {
            let carry = (self.low >> 32) as u8;
            let mut temp = self.cache;
            loop {
                self.out.push(temp.wrapping_add(carry));
                temp = 0xFF;
                self.cache_size -= 1;
                if self.cache_size == 0 {
                    break;
                }
            }
            self.cache = ((self.low >> 24) & 0xFF) as u8;
        }
        self.cache_size += 1;
        self.low = (self.low & 0x00FF_FFFF) << 8;
    }

    pub fn finish(mut self) -> Vec<u8> {
        for _ in 0..5 {
            self.shift_low();
        }
        // 先頭バイトは常に 0 なので捨てる
        self.out.remove(0);
        self.out
    }
}
