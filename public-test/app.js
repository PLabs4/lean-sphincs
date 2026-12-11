import { IPHONE_MODELS, IPAD_MODELS, lookupAndroid, pickAndroidMemory } from "./devices.js?v=19";

const banner = document.querySelector("#detect-banner");
const grid = document.querySelector("#config-grid");
const modelPick = document.querySelector("#model-pick");
const modelLabel = document.querySelector("#model-label");
const modelSelect = document.querySelector("#device-model");
const manualBox = document.querySelector("#manual-config");
const manualChip = document.querySelector("#manual-chip");
const manualCores = document.querySelector("#manual-cores");
const manualMemory = document.querySelector("#manual-memory");
const ramPick = document.querySelector("#ram-pick");
const ramSelect = document.querySelector("#ram-variant");
const startBtn = document.querySelector("#start-btn");
const statusEl = document.querySelector("#status");
const historyBody = document.querySelector("#history-body");
const historyEmpty = document.querySelector("#history-empty");
const historyScroll = document.querySelector("#history-scroll");
const historyMore = document.querySelector("#history-more");
const historySentinel = document.querySelector("#history-sentinel");
const participantCount = document.querySelector("#participant-count");
const sharePanel = document.querySelector("#share-panel");
const shareCard = document.querySelector("#share-card");
const shareStatus = document.querySelector("#share-status");
const shareBtn = document.querySelector("#share-btn");
let shareBlob = null;
let shareObjectUrl = "";
const PAGE_SIZE = 20;

const cards = {
  eoa: document.querySelector("#card-eoa"),
  std: document.querySelector("#card-std"),
  auto: document.querySelector("#card-auto"),
};

const state = {
  ready: false,
  running: false,
  filter: "all",
  device: null,
  config: null,
  history: [],
  historyTotal: 0,
  participants: 0,
  loadingMore: false,
  historySeq: 0,
  lastRun: null,
  lastConfig: null,
};

function participantId() {
  const key = "public-test-participant-id";
  let id = localStorage.getItem(key);
  if (!id) {
    id = crypto.randomUUID
      ? crypto.randomUUID()
      : Array.from(crypto.getRandomValues(new Uint8Array(16)), (byte) => byte.toString(16).padStart(2, "0")).join("");
    localStorage.setItem(key, id);
  }
  return id;
}

function renderStats() {
  participantCount.textContent = String(state.participants);
}

function historyQuery(offset, limit) {
  const params = new URLSearchParams({
    offset: String(offset),
    limit: String(limit),
  });
  if (state.filter !== "all") params.set("end", state.filter);
  return "api/history?" + params.toString();
}

async function fetchHistory(offset, limit) {
  const response = await fetch(historyQuery(offset, limit), { cache: "no-store" });
  if (!response.ok) throw new Error("Could not load history");
  return response.json();
}

async function loadHistory() {
  const seq = ++state.historySeq;
  const data = await fetchHistory(0, PAGE_SIZE);
  if (seq !== state.historySeq) return;
  state.history = Array.isArray(data.records) ? data.records : [];
  state.historyTotal = data.total || 0;
  state.participants = data.participants || 0;
  renderStats();
  renderHistory();
  await fillHistoryIfNeeded();
}

async function reloadLoadedHistory() {
  const seq = ++state.historySeq;
  const limit = Math.max(PAGE_SIZE, state.history.length || PAGE_SIZE);
  const data = await fetchHistory(0, limit);
  if (seq !== state.historySeq) return;
  state.history = Array.isArray(data.records) ? data.records : [];
  state.historyTotal = data.total || 0;
  state.participants = data.participants || 0;
  renderStats();
  renderHistory();
}

async function loadMoreHistory() {
  if (state.loadingMore || state.history.length >= state.historyTotal) return;
  state.loadingMore = true;
  historyMore.textContent = "Loading more records…";
  const seq = state.historySeq;
  try {
    const data = await fetchHistory(state.history.length, PAGE_SIZE);
    if (seq !== state.historySeq) return;
    const seen = new Set(state.history.map((row) => row.id));
    (data.records || []).forEach((row) => {
      if (!seen.has(row.id)) state.history.push(row);
    });
    state.historyTotal = data.total || state.historyTotal;
    state.participants = data.participants || state.participants;
    renderStats();
    renderHistory();
  } finally {
    state.loadingMore = false;
  }
}

async function fillHistoryIfNeeded() {
  let guard = 0;
  while (
    guard < 8 &&
    state.history.length < state.historyTotal &&
    historyScroll.scrollHeight <= historyScroll.clientHeight + 8
  ) {
    guard += 1;
    await loadMoreHistory();
  }
}

function simpleDeviceLine(config) {
  if (!config) return "";
  const parts = [config.modelOrChip, config.cores ? config.cores + " cores" : "", config.memory]
    .filter((part) => part && part !== "—");
  return parts.join(" · ");
}

function shareCardUrl() {
  const config = state.lastConfig || snapshotConfig();
  const params = new URLSearchParams({
    eoa: state.lastRun ? state.lastRun.eoa : "",
    std: state.lastRun ? state.lastRun.std : "",
    auto: state.lastRun ? state.lastRun.auto : "",
    device: simpleDeviceLine(config),
    img: "5",
  });
  return "share-card.png?" + params.toString();
}

async function prepareShareImage() {
  shareBlob = null;
  shareBtn.disabled = true;
  shareBtn.textContent = "Share on X";
  shareStatus.textContent = "Preparing the share image…";
  shareCard.hidden = true;
  try {
    const response = await fetch(shareCardUrl(), { cache: "no-store" });
    if (!response.ok) throw new Error("Could not create the share image");
    shareBlob = await response.blob();
    if (shareObjectUrl) URL.revokeObjectURL(shareObjectUrl);
    shareObjectUrl = URL.createObjectURL(shareBlob);
    shareCard.src = shareObjectUrl;
    shareCard.hidden = false;
    shareStatus.textContent = "";
    shareBtn.disabled = false;
  } catch (error) {
    shareStatus.textContent = error.message || "Could not create the share image";
  }
}

function shareOnX() {
  if (!shareBlob) {
    shareStatus.textContent = "The share image is not ready yet.";
    return;
  }
  if (!navigator.clipboard || !window.ClipboardItem) {
    shareStatus.textContent = "This browser cannot copy the image.";
    return;
  }
  const pngBlob = shareBlob.type === "image/png" ? shareBlob : new Blob([shareBlob], { type: "image/png" });
  const copying = navigator.clipboard.write([
    new ClipboardItem({ "image/png": Promise.resolve(pngBlob) }),
  ]);
  const shareText = "I just ran a simulation test of how long it takes to generate a post-quantum account on Ethereum\n\n" + location.origin + location.pathname;
  window.open(
    "https://x.com/intent/post?text=" + encodeURIComponent(shareText),
    "share-on-x",
    "popup=yes,width=620,height=720",
  );
  copying.then(() => {
    shareStatus.textContent = "Image copied. Paste it in the X window.";
  }).catch(() => {
    shareStatus.textContent = "Could not copy the image. Allow clipboard access and try again.";
  });
}

function formatStoredTime(value) {
  const date = new Date(value);
  if (Number.isNaN(date.getTime())) return value || "—";
  return date.toLocaleString("en-US", {
    month: "short",
    day: "numeric",
    hour: "2-digit",
    minute: "2-digit",
    hour12: false,
  });
}

function historyConfiguration(row) {
  const model = row.modelOrChip && row.modelOrChip !== "—" ? row.modelOrChip : "";
  const processor = row.processor && row.processor !== "—" && row.processor !== model ? row.processor : "";
  const cores = row.cores || row.logicalCores;
  const memory = displayValue(row.memory || row.memoryTier || "");
  const details = [
    processor,
    cores && cores !== "—" && cores !== "Unavailable" ? cores + " cores" : "",
    memory && memory !== "—" ? memory : "",
    row.os,
    row.browser,
  ].filter((part) => part && part !== "—");
  return {
    model: model || processor || "—",
    details: details.join(" · "),
  };
}

function historyCell(text, className, label) {
  const td = document.createElement("td");
  if (className) td.className = className;
  if (label) td.dataset.label = label;
  td.textContent = text == null || text === "" ? "—" : String(text);
  return td;
}

function watchHistory() {
  const source = new EventSource("api/history/stream");
  source.onmessage = () => {
    reloadLoadedHistory().catch(() => {});
  };
}

function browserName() {
  const ua = navigator.userAgent;
  if (/Edg\//.test(ua)) return "Edge";
  if (/CriOS\//.test(ua)) return "Chrome";
  if (/Chrome\//.test(ua)) return "Chrome";
  if (/Firefox\//.test(ua) || /FxiOS\//.test(ua)) return "Firefox";
  if (/Safari\//.test(ua)) return "Safari";
  return "Other browser";
}

function isIPad() {
  return /iPad/.test(navigator.userAgent) || (navigator.platform === "MacIntel" && navigator.maxTouchPoints > 1 && !/iPhone/.test(navigator.userAgent));
}

function isIPhone() {
  return /iPhone|iPod/.test(navigator.userAgent);
}

function isAndroid() {
  return /Android/.test(navigator.userAgent);
}

function isPhoneClass() {
  if (isIPhone() || isIPad() || isAndroid()) return true;
  if (navigator.userAgentData && navigator.userAgentData.mobile) return true;
  return /Mobile|Tablet/.test(navigator.userAgent);
}

function osName() {
  const ua = navigator.userAgent;
  if (/Android/.test(ua)) return "Android";
  if (isIPhone() || isIPad()) return /iPad/.test(ua) || isIPad() ? "iPadOS" : "iOS";
  if (/Mac OS X/.test(ua)) return "macOS";
  if (/Windows/.test(ua)) return "Windows";
  if (/Linux/.test(ua)) return "Linux";
  return (navigator.userAgentData && navigator.userAgentData.platform) || "Unavailable";
}

function memoryTier() {
  if (typeof navigator.deviceMemory === "number") return navigator.deviceMemory + " GB";
  return "Unavailable";
}

function logicalCores() {
  if (typeof navigator.hardwareConcurrency === "number") return String(navigator.hardwareConcurrency);
  return "Unavailable";
}

function gpuRenderer() {
  try {
    const canvas = document.createElement("canvas");
    const gl = canvas.getContext("webgl") || canvas.getContext("experimental-webgl");
    if (!gl) return "Unavailable";
    const ext = gl.getExtension("WEBGL_debug_renderer_info");
    const value = ext ? gl.getParameter(ext.UNMASKED_RENDERER_WEBGL) : gl.getParameter(gl.RENDERER);
    return value ? String(value) : "Unavailable";
  } catch {
    return "Unavailable";
  }
}

function chipFromGpu(renderer) {
  const apple = renderer.match(/Apple\s+M\d+(?:\s+(?:Pro|Max|Ultra))?/i);
  if (apple) return apple[0];
  return renderer;
}

async function highEntropy() {
  if (!navigator.userAgentData || !navigator.userAgentData.getHighEntropyValues) return {};
  try {
    return await navigator.userAgentData.getHighEntropyValues([
      "architecture",
      "bitness",
      "model",
      "platform",
      "platformVersion",
    ]);
  } catch {
    return {};
  }
}

function androidModelFromUa() {
  const match = navigator.userAgent.match(/Android [^;]*; ([^)]+)\)/);
  if (!match) return "";
  return match[1].replace(/\s+Build\/.*$/, "").trim();
}

function formatTime(ms) {
  if (ms < 1000) return ms.toFixed(1) + " ms";
  if (ms < 60000) return (ms / 1000).toFixed(2) + " s";
  const minutes = Math.floor(ms / 60000);
  const seconds = ((ms % 60000) / 1000).toFixed(1);
  return minutes + " min " + seconds + " s";
}

function shortId(id) {
  if (!id) return "—";
  if (id.length <= 20) return id;
  return id.slice(0, 10) + "…" + id.slice(-8);
}

function setField(card, name, text, title) {
  const node = card.querySelector('[data-field="' + name + '"]');
  node.textContent = text;
  if (title) node.title = title;
  else node.removeAttribute("title");
}

function resetCards() {
  Object.values(cards).forEach((card) => {
    setField(card, "time", "—");
    setField(card, "result", "—");
    setField(card, "id", "—");
  });
}

function renderFields(fields) {
  grid.replaceChildren();
  fields.forEach(([label, value]) => {
    const item = document.createElement("div");
    const dt = document.createElement("dt");
    const dd = document.createElement("dd");
    dt.textContent = label;
    dd.textContent = value || "—";
    item.append(dt, dd);
    grid.append(item);
  });
}

function fillSelect(select, options, placeholder) {
  select.replaceChildren();
  const empty = document.createElement("option");
  empty.value = "";
  empty.textContent = placeholder;
  select.append(empty);
  options.forEach((item) => {
    const option = document.createElement("option");
    option.value = item.id || item;
    option.textContent = item.name || item;
    select.append(option);
  });
}

function configComplete() {
  const config = state.config;
  if (!config) return false;
  if (config.needsModel && !config.model) return false;
  if (config.needsManual && (!config.chip || !config.cores || !config.memory)) return false;
  if (config.needsRam && !config.memory) return false;
  return true;
}

function updateStartState() {
  startBtn.disabled = !state.ready || state.running || !configComplete();
}

function snapshotConfig() {
  const device = state.device;
  const config = state.config;
  return {
    end: device.phone ? "Mobile" : "Desktop",
    environment: device.phone ? "App wallet" : "Plugin wallet",
    browser: device.browser,
    modelOrChip: config.model || config.chipName || "—",
    processor: config.chip || config.architecture || "—",
    cores: String(config.cores || device.cores),
    logicalCores: device.cores,
    memory: config.memory || device.memoryTier,
    memoryTier: device.memoryTier,
    architecture: device.architecture,
    os: device.os,
  };
}

function applyManual() {
  if (!state.config || !state.config.needsManual) return;
  state.config.chip = manualChip.value.trim();
  state.config.cores = manualCores.value.trim();
  state.config.memory = manualMemory.value.trim();
  renderCurrent();
}

function renderCurrent() {
  const device = state.device;
  const config = state.config;
  if (device.kind === "desktop") {
    renderFields([
      ["Device type", "Desktop"],
      ["Browser", device.browser],
      ["OS", device.os],
      ["Architecture", device.architecture],
      ["Chip or GPU", config.chipName],
      ["Logical cores", device.cores],
      ["Memory tier", device.memoryTier],
    ]);
  } else if (device.kind === "android") {
    renderFields([
      ["Device type", "Mobile"],
      ["Browser", device.browser],
      ["OS", device.os],
      ["Model", config.model || "Unavailable"],
      ["Processor", config.chip || "—"],
      ["Cores", config.cores || "—"],
      ["Memory", config.memory || "—"],
      ["Logical cores", device.cores],
      ["Memory tier", device.memoryTier],
    ]);
  } else {
    renderFields([
      ["Device type", "Mobile"],
      ["Browser", device.browser],
      ["OS", device.os],
      ["Model", config.model || "Select a model"],
      ["Processor", config.chip || "—"],
      ["Cores", config.cores || "—"],
      ["Memory", config.memory || "—"],
      ["Logical cores", device.cores],
      ["Memory tier", device.memoryTier],
    ]);
  }
  updateStartState();
}

function applyAppleModel() {
  const list = state.device.kind === "ipad" ? IPAD_MODELS : IPHONE_MODELS;
  const selected = list.find((item) => item.id === modelSelect.value);
  state.config.model = selected ? selected.name : "";
  state.config.needsManual = Boolean(selected && selected.id === "other");
  manualBox.hidden = !state.config.needsManual;
  if (selected && selected.id !== "other") {
    state.config.chip = selected.chip;
    state.config.cores = String(selected.cores);
    state.config.memory = selected.memory;
    state.config.model = selected.name;
  } else if (selected && selected.id === "other") {
    state.config.chip = manualChip.value.trim();
    state.config.cores = manualCores.value.trim();
    state.config.memory = manualMemory.value.trim();
  } else {
    state.config.chip = "";
    state.config.cores = "";
    state.config.memory = "";
  }
  renderCurrent();
}

function applyAndroidLookup() {
  const model = state.config.model;
  const found = lookupAndroid(model);
  ramPick.hidden = true;
  manualBox.hidden = true;
  state.config.needsManual = false;
  state.config.needsRam = false;
  if (!found) {
    state.config.needsManual = true;
    manualBox.hidden = false;
    state.config.chip = manualChip.value.trim();
    state.config.cores = manualCores.value.trim() || state.device.cores;
    state.config.memory = manualMemory.value.trim();
    if (!manualCores.value) manualCores.value = state.device.cores === "Unavailable" ? "" : state.device.cores;
    renderCurrent();
    return;
  }
  state.config.chip = found.chip;
  state.config.cores = String(found.cores);
  if (found.memory.length > 1) {
    state.config.needsRam = true;
    ramPick.hidden = false;
    fillSelect(ramSelect, found.memory, "Confirm memory");
    const guessed = pickAndroidMemory(found.memory, navigator.deviceMemory);
    if (guessed) {
      ramSelect.value = guessed;
      state.config.memory = guessed;
    } else {
      state.config.memory = "";
    }
  } else {
    state.config.memory = found.memory[0] || "";
  }
  renderCurrent();
}

function displayValue(value) {
  const labels = {
    "网页端": "Desktop",
    "手机端": "Mobile",
    "插件钱包": "Plugin wallet",
    "App 钱包": "App wallet",
    "以太坊账户": "EOA",
    "标准模式": "PQA-Standard",
    "自动模式": "PQA-Automated",
    "成功": "Success",
    "失败": "Failed",
    "无法读取": "Unavailable",
  };
  return labels[value] || value;
}

function displayElapsed(value) {
  return String(value || "")
    .replace(/(\d+) 分 /g, "$1 min ")
    .replace(/ 秒/g, " s");
}

function renderHistory() {
  const rows = state.history;
  historyBody.replaceChildren();
  historyEmpty.hidden = rows.length > 0;
  if (rows.length === 0) historyMore.textContent = "";
  else if (state.history.length < state.historyTotal) historyMore.textContent = "Scroll down to load more records";
  else historyMore.textContent = "All records are shown";
  rows.forEach((row) => {
    const tr = document.createElement("tr");
    const profile = displayValue(row.profile) || "—";
    const result = displayValue(row.result) || "—";
    const config = historyConfiguration(row);
    const account = historyCell(profile, "history-account history-account-" + profile.toLowerCase().replace(/[^a-z0-9]+/g, "-"), "Account");
    const elapsed = historyCell(displayElapsed(row.elapsed), "history-elapsed", "Generation time");
    const outcome = historyCell(result, result === "Failed" ? "history-result is-failed" : "history-result", "Result");
    const device = historyCell(displayValue(row.end), "history-device", "Device");
    const configuration = document.createElement("td");
    configuration.className = "history-config";
    configuration.dataset.label = "Configuration";
    const configBody = document.createElement("div");
    configBody.className = "history-config-body";
    const model = document.createElement("strong");
    model.textContent = config.model;
    configBody.append(model);
    if (config.details) {
      const details = document.createElement("span");
      details.textContent = config.details;
      configBody.append(details);
    }
    configuration.append(configBody);
    const time = historyCell(formatStoredTime(row.time), "history-time", "Time");
    tr.append(account, elapsed, outcome, device, configuration, time);
    historyBody.append(tr);
  });
}

async function recordResult(kind, result, config) {
  const profile = kind === "eoa" ? "EOA" : kind === "std" ? "PQA-Standard" : "PQA-Automated";
  const response = await fetch("api/history", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({
      ...config,
      profile,
      participantId: participantId(),
      elapsed: formatTime(result.elapsed),
      result: result.ok ? "Success" : "Failed",
    }),
  });
  if (!response.ok) throw new Error("Could not save history");
  await reloadLoadedHistory();
}

async function detect() {
  const hints = await highEntropy();
  const phone = isPhoneClass();
  const kind = isIPhone() ? "iphone" : isIPad() ? "ipad" : isAndroid() ? "android" : phone ? "android" : "desktop";
  const architecture = hints.architecture
    ? hints.architecture + (hints.bitness ? " " + hints.bitness : "")
    : "Unavailable";
  const renderer = gpuRenderer();
  state.device = {
    phone,
    kind,
    browser: browserName(),
    os: hints.platform || osName(),
    architecture,
    cores: logicalCores(),
    memoryTier: memoryTier(),
    renderer,
  };

  banner.textContent = phone
    ? "Detected as mobile. This run will be collected as real-device performance data."
    : "Detected as desktop. This run will be collected as real-device performance data.";

  if (kind === "desktop") {
    modelPick.hidden = true;
    manualBox.hidden = true;
    ramPick.hidden = true;
    state.config = {
      model: "",
      chipName: chipFromGpu(renderer),
      chip: chipFromGpu(renderer),
      architecture,
      cores: state.device.cores,
      memory: state.device.memoryTier,
      needsModel: false,
      needsManual: false,
      needsRam: false,
    };
    renderCurrent();
    return;
  }

  if (kind === "iphone" || kind === "ipad") {
    modelPick.hidden = false;
    modelLabel.textContent = kind === "ipad" ? "Select iPad model" : "Select iPhone model";
    fillSelect(modelSelect, kind === "ipad" ? IPAD_MODELS : IPHONE_MODELS, "Select a model");
    state.config = {
      model: "",
      chip: "",
      cores: "",
      memory: "",
      needsModel: true,
      needsManual: false,
      needsRam: false,
    };
    renderCurrent();
    return;
  }

  const detected = (hints.model || androidModelFromUa() || "").trim();
  modelPick.hidden = true;
  state.config = {
    model: detected,
    chip: "",
    cores: "",
    memory: "",
    needsModel: false,
    needsManual: false,
    needsRam: false,
  };
  applyAndroidLookup();
}

const worker = new Worker(new URL("./worker.js?v=19", import.meta.url));
let runConfig = null;

worker.onmessage = (event) => {
  const message = event.data;
  if (message.type === "ready") {
    state.ready = true;
    if (!state.running) statusEl.textContent = "Click to generate EOA, PQA-Standard, and PQA-Automated accounts in order.";
    updateStartState();
    return;
  }
  if (message.type === "stage") {
    statusEl.textContent = message.label;
    return;
  }
  if (message.type === "progress") {
    const percent = message.total ? Math.floor((message.done / message.total) * 100) : 0;
    statusEl.textContent = "Generating " + message.label + " " + percent + "%";
    return;
  }
  if (message.type === "result") {
    const card = cards[message.kind];
    setField(card, "time", formatTime(message.elapsed));
    setField(card, "result", message.ok ? "Success" : "Failed");
    setField(card, "id", shortId(message.id), message.id);
    if (!state.lastRun) state.lastRun = { eoa: "—", std: "—", auto: "—" };
    state.lastRun[message.kind] = formatTime(message.elapsed);
    recordResult(message.kind, message, runConfig).catch((error) => {
      statusEl.textContent = error.message || "Could not save history";
    });
    return;
  }
  if (message.type === "done") {
    state.running = false;
    statusEl.textContent = "Generation complete. Records have been saved to history.";
    sharePanel.hidden = false;
    prepareShareImage();
    updateStartState();
    return;
  }
  if (message.type === "error") {
    state.running = false;
    statusEl.textContent = "Generation failed: " + message.message;
    updateStartState();
  }
};

worker.onerror = () => {
  state.ready = false;
  statusEl.textContent = "Could not load the generation program.";
  updateStartState();
};

shareBtn.addEventListener("click", () => {
  shareOnX();
});

startBtn.addEventListener("click", () => {
  if (!state.ready || state.running || !configComplete()) return;
  state.running = true;
  state.lastRun = null;
  state.lastConfig = null;
  sharePanel.hidden = true;
  runConfig = snapshotConfig();
  state.lastConfig = runConfig;
  resetCards();
  updateStartState();
  statusEl.textContent = "Generating EOA";
  worker.postMessage({ type: "run" });
});

modelSelect.addEventListener("change", applyAppleModel);
ramSelect.addEventListener("change", () => {
  state.config.memory = ramSelect.value;
  renderCurrent();
});
manualChip.addEventListener("input", applyManual);
manualCores.addEventListener("input", applyManual);
manualMemory.addEventListener("input", applyManual);

document.querySelectorAll("[data-filter]").forEach((chip) => {
  chip.addEventListener("click", () => {
    document.querySelectorAll("[data-filter]").forEach((other) => other.classList.remove("is-on"));
    chip.classList.add("is-on");
    state.filter = chip.dataset.filter;
    historyScroll.scrollTop = 0;
    loadHistory().catch(() => {
      statusEl.textContent = "Could not load history";
    });
  });
});

historyScroll.addEventListener("scroll", () => {
  if (historyScroll.scrollTop + historyScroll.clientHeight >= historyScroll.scrollHeight - 48) {
    loadMoreHistory().catch(() => {
      historyMore.textContent = "Could not load more records";
    });
  }
});

const historyObserver = new IntersectionObserver((entries) => {
  if (entries.some((entry) => entry.isIntersecting)) {
    loadMoreHistory().catch(() => {
      historyMore.textContent = "Could not load more records";
    });
  }
}, { root: historyScroll, rootMargin: "80px" });
historyObserver.observe(historySentinel);

startBtn.disabled = true;
statusEl.textContent = "Preparing the generation program…";
renderHistory();
loadHistory().catch(() => {
  statusEl.textContent = "Could not load history";
});
watchHistory();
detect();
worker.postMessage({ type: "init" });
