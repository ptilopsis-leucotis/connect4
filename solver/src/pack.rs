//! 符号列を 64 文字の ASCII 文字列にする (base64 と同じ文字集合)。
const ALPHA: &[u8; 64] =
    b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

pub fn to_text(bytes: &[u8]) -> String {
    let mut out = String::new();
    let mut acc: u32 = 0;
    let mut n: u32 = 0;
    for &b in bytes {
        acc = (acc << 8) | b as u32;
        n += 8;
        while n >= 6 {
            n -= 6;
            out.push(ALPHA[((acc >> n) & 63) as usize] as char);
        }
        acc &= (1 << n) - 1;
    }
    if n > 0 {
        out.push(ALPHA[((acc << (6 - n)) & 63) as usize] as char);
    }
    out
}
