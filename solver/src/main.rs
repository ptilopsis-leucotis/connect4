mod board;
mod coder;
mod pack;
mod dtw;
mod best;
mod model;
mod walk;

use std::time::Instant;

fn run(args: &[String]) -> Result<(), String> {
    let tt_bits: u32 = match args.get(1) {
        Some(s) => s.parse().map_err(|_| "TT_BITS が数値でない")?,
        None => 26,
    };
    let t0 = Instant::now();
    let bytes = walk::Walker::new(board::Geo::new(7, 6), tt_bits).run()?;
    let text = pack::to_text(&bytes);
    std::fs::write(&args[0], &text).map_err(|e| e.to_string())?;
    println!("出力: {} B, {} 文字, {:.1}s", bytes.len(), text.len(), t0.elapsed().as_secs_f64());
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        eprintln!(
            "usage: c4proof OUT.txt [TT_BITS]
  7x6、初手は中央。先手の最善手の列を範囲符号にして出力する。
  置換表のメモリ = 8*2^TT_BITS B (既定 26)"
        );
        std::process::exit(1);
    }
    if let Err(e) = run(&args) {
        eprintln!("c4proof: {}", e);
        std::process::exit(1);
    }
}
