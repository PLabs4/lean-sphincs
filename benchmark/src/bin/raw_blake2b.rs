use blake2::digest::{Update, VariableOutput};
use blake2::Blake2bVar;
use std::hint::black_box;
use std::time::Instant;

fn blake2b18(data: &[u8]) -> u8 {
    let mut out = [0u8; 18];
    let mut hasher = Blake2bVar::new(18).expect("blake2b output length");
    hasher.update(data);
    hasher.finalize_variable(&mut out).expect("blake2b finalize");
    out[0]
}

fn main() {
    let mut input = [0u8; 58];
    for (i, byte) in input.iter_mut().enumerate() {
        *byte = i as u8;
    }
    for i in 0..2_000u32 {
        input[0] = i as u8;
        black_box(blake2b18(&input));
    }
    let iterations = 400_000u32;
    let started = Instant::now();
    let mut sink = 0u8;
    for i in 0..iterations {
        input[0] = i as u8;
        input[1] = (i >> 8) as u8;
        sink ^= blake2b18(&input);
    }
    let elapsed = started.elapsed().as_secs_f64();
    black_box(sink);
    let ns = elapsed * 1e9 / f64::from(iterations);
    println!("raw,blake2b-58,{iterations},{elapsed:.6},{ns:.2}");
}
