# public test

Browser page that measures EOA generation, then multi-core PQA-Standard and PQA-Automated generation with the base hashes (SHAKE256 + Keccak-256) and with Blake2b + Blake2s, and collects the results with the static compute configuration.

## Run

```sh
cd public-test
python3 server.py
```

The page is served at `http://127.0.0.1:8767/`.

`PUBLIC_TEST_HOST`, `PUBLIC_TEST_PORT`, and `PUBLIC_TEST_PREFIX` set the listen address, port, and public path prefix.

## Rebuild the generation program

```sh
cd public-test/wasm
cargo build --release --target wasm32-unknown-unknown
cp target/wasm32-unknown-unknown/release/public_test.wasm ../public-test.wasm
```
