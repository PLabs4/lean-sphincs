let api = null;

function hex(bytes) {
  return Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");
}

function read(ptr, len) {
  return new Uint8Array(api.memory.buffer, ptr, len).slice();
}

function writeSeed(seed) {
  new Uint8Array(api.memory.buffer, api.seed_ptr(), 32).set(seed);
}

function randomSeed() {
  const seed = new Uint8Array(32);
  crypto.getRandomValues(seed);
  return seed;
}

async function load() {
  const response = await fetch(new URL("public-test.wasm?v=19", self.location.href));
  if (!response.ok) throw new Error("Could not load the generation program");
  const { instance } = await WebAssembly.instantiate(await response.arrayBuffer(), {});
  api = instance.exports;
  if (api.keccak_empty_ok() !== 1) throw new Error("Hash implementation check failed");
}

function generateEoa() {
  writeSeed(randomSeed());
  const started = performance.now();
  const ok = api.eoa_generate() === 1;
  const elapsed = performance.now() - started;
  const checked = ok && api.eoa_rederive() === 1;
  return {
    ok: checked,
    elapsed,
    id: "0x" + hex(read(api.eoa_addr_ptr(), 20)),
  };
}

function generatedKeyOk(finished, pk) {
  return finished && pk.length === 36 && pk.some((byte) => byte !== 0);
}

self.onmessage = async (event) => {
  const message = event.data;
  try {
    if (message.type === "init") {
      await load();
      self.postMessage({ type: "ready" });
      return;
    }
    if (message.type !== "run") return;

    self.postMessage({ type: "stage", label: "Generating EOA" });
    const eoa = generateEoa();
    self.postMessage({ type: "result", kind: "eoa", ...eoa });

    self.postMessage({ type: "stage", label: "Generating PQA-Standard" });
    writeSeed(randomSeed());
    if (api.keygen_start(10) !== 1) throw new Error("PQA-Standard could not start");
    const stdTotal = api.keygen_total();
    let stdStarted = performance.now();
    let done = 0;
    while (done < stdTotal) {
      done = api.keygen_step(32);
      self.postMessage({ type: "progress", label: "PQA-Standard", done, total: stdTotal });
    }
    const stdOk = api.keygen_finish() === 1;
    const stdElapsed = performance.now() - stdStarted;
    const stdPk = read(api.pk_ptr(), 36);
    self.postMessage({
      type: "result",
      kind: "std",
      ok: generatedKeyOk(stdOk, stdPk),
      elapsed: stdElapsed,
      id: hex(stdPk),
    });

    self.postMessage({ type: "stage", label: "Generating PQA-Automated" });
    writeSeed(randomSeed());
    if (api.keygen_start(18) !== 1) throw new Error("PQA-Automated could not start");
    const autoTotal = api.keygen_total();
    const autoStarted = performance.now();
    done = 0;
    while (done < autoTotal) {
      done = api.keygen_step(64);
      if (done === autoTotal || done % 2048 === 0) {
        self.postMessage({ type: "progress", label: "PQA-Automated", done, total: autoTotal });
      }
    }
    const autoOk = api.keygen_finish() === 1;
    const autoElapsed = performance.now() - autoStarted;
    const autoPk = read(api.pk_ptr(), 36);
    self.postMessage({
      type: "result",
      kind: "auto",
      ok: generatedKeyOk(autoOk, autoPk),
      elapsed: autoElapsed,
      id: hex(autoPk),
    });

    self.postMessage({ type: "done" });
  } catch (error) {
    self.postMessage({ type: "error", message: error && error.message ? error.message : String(error) });
  }
};
