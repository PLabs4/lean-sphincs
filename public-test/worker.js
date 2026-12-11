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

function writePublic(p) {
  new Uint8Array(api.memory.buffer, api.public_ptr(), 18).set(p);
}

async function load() {
  const response = await fetch(new URL("public-test.wasm?v=20", self.location.href));
  if (!response.ok) throw new Error("Could not load the generation program");
  const { instance } = await WebAssembly.instantiate(await response.arrayBuffer(), {});
  api = instance.exports;
  if (api.keccak_empty_ok() !== 1) throw new Error("Hash implementation check failed");
}

function generateEoa(seed) {
  writeSeed(seed);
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

self.onmessage = async (event) => {
  const message = event.data;
  const reply = (payload, transfer) => {
    self.postMessage({ ...payload, requestId: message.requestId, jobId: message.jobId }, transfer || []);
  };
  try {
    if (message.type === "init") {
      await load();
      self.postMessage({ type: "ready", role: message.role || "worker" });
      return;
    }
    if (message.type === "eoa") {
      reply({ type: "eoa", ...generateEoa(message.seed) });
      return;
    }
    if (message.type === "prepare") {
      writeSeed(message.seed);
      if (api.prepare_kind(message.kind, message.b) !== 1) {
        throw new Error("Key generation could not start");
      }
      reply({ type: "prepared", p: read(api.public_ptr(), 18) });
      return;
    }
    if (message.type === "leaves") {
      writeSeed(message.seed);
      writePublic(message.p);
      const pieces = [];
      let produced = 0;
      for (let at = message.start; at < message.end; ) {
        const count = Math.min(32, message.end - at);
        const ptr = api.compute_leaves(message.kind, at, count);
        pieces.push(read(ptr, count * 18));
        produced += count;
        at += count;
        self.postMessage({ type: "chunk", jobId: message.jobId, requestId: message.requestId, count });
      }
      const bytes = new Uint8Array(produced * 18);
      let offset = 0;
      pieces.forEach((piece) => {
        bytes.set(piece, offset);
        offset += piece.length;
      });
      reply({ type: "leaves", start: message.start, bytes }, [bytes.buffer]);
      return;
    }
    if (message.type === "finish") {
      writeSeed(message.seed);
      writePublic(message.p);
      const ptr = api.store_ptr(message.leaves.length);
      new Uint8Array(api.memory.buffer, ptr, message.leaves.length).set(message.leaves);
      const ok = api.finish_stored(message.kind, message.b) === 1;
      const pk = read(api.pk_ptr(), 36);
      reply({
        type: "finished",
        ok: ok && pk.length === 36 && pk.some((byte) => byte !== 0),
        id: hex(pk),
      });
    }
  } catch (error) {
    self.postMessage({
      type: "error",
      requestId: message.requestId,
      jobId: message.jobId,
      message: error && error.message ? error.message : String(error),
    });
  }
};
