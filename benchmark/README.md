# benchmark

Native benchmark for leanSPHINCS Automated key generation (`b = 18`).

It times complete key generation with the current hashes (SHAKE256 and Keccak-256),
with Blake2s or Blake3 in their place, on one thread and on every available thread.
The replacement hashes keep the same key-generation structure and produce different
public keys, so those keys are not leanSPHINCS-compatible. It also times the three
hashes on inputs of 58, 688, 4,096, 65,536, and 1,048,576 bytes.

## Run

```sh
cd benchmark
cargo run --release --bin benchmark
cargo run --release --bin raw-blake2b
python3 render_keygen_figure.py
```

Recorded output from the Apple M4 Pro runs is in [results](results/).
The rendered comparison figure is [leansphincs-automated-keygen.png](leansphincs-automated-keygen.png).
