# benchmark

Native benchmark for leanSPHINCS Automated key generation (`b = 18`).

It times complete key generation with the current hash pair, SHAKE256 and
Keccak-256, and with Blake2b and Blake2s, on one thread and on every available
thread. The Blake2 pair keeps the same key-generation structure and produces a
different public key, so that key is not leanSPHINCS-compatible.

Blake2b and Blake2s follow this placement: keyed Blake2b-512 derives the public
parameter; each chain secret and each chain step use Blake2s-256; the one-time
public key and each Merkle parent use Blake2b-512. Each digest keeps its first
18 bytes, the leanSPHINCS hash width.

## Run

```sh
cd benchmark
cargo run --release --bin benchmark
python3 render_keygen_figure.py
```

Recorded output from the Apple M4 Pro runs is in [results](results/).
The rendered comparison figure is [automated-pq-wallet-generation.png](automated-pq-wallet-generation.png).
