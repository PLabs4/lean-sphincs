import { IPHONE_MODELS, IPAD_MODELS, lookupAndroid, pickAndroidMemory } from "./devices.js?v=28";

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
const walletBtn = document.querySelector("#wallet-btn");
const walletModal = document.querySelector("#wallet-modal");
const walletModalTitle = document.querySelector("#wallet-modal-title");
const walletModalCopy = document.querySelector("#wallet-modal-copy");
const walletChoices = document.querySelector("#wallet-choices");
const walletManual = document.querySelector("#wallet-manual");
const walletAddressInput = document.querySelector("#wallet-address-input");
const walletModalStatus = document.querySelector("#wallet-modal-status");
const walletConnectBtn = document.querySelector("#wallet-connect-btn");
const walletSaveBtn = document.querySelector("#wallet-save-btn");
const walletSkipBtn = document.querySelector("#wallet-skip-btn");
const walletDisconnectBtn = document.querySelector("#wallet-disconnect-btn");
const walletCancelBtn = document.querySelector("#wallet-cancel-btn");
const discoveredWallets = new Map();
let walletPrompt = null;
const statusEl = document.querySelector("#status");
const historyEmpty = document.querySelector("#history-empty");
const historyChart = document.querySelector("#history-chart");
const historyChartWrap = document.querySelector("#history-chart-wrap");
const historyLegend = document.querySelector("#history-legend");
const historyTooltip = document.querySelector("#history-tooltip");
const historyPoint = document.querySelector("#history-point");
const participantCount = document.querySelector("#participant-count");
const sharePanel = document.querySelector("#share-panel");
const shareCard = document.querySelector("#share-card");
const shareStatus = document.querySelector("#share-status");
const shareBtn = document.querySelector("#share-btn");
let shareBlob = null;
let shareObjectUrl = "";
const PAGE_SIZE = 20;
const CHART_SERIES = [
  { id: "std", label: "PQA-Standard base", color: "#4263eb", profiles: ["PQA-Standard base", "PQA-Standard", "标准模式"] },
  { id: "auto", label: "PQA-Automated base", color: "#7048e8", profiles: ["PQA-Automated base", "PQA-Automated", "自动模式"] },
  { id: "stdBlake", label: "PQA-Standard Blake2", color: "#e67700", profiles: ["PQA-Standard Blake2"] },
  { id: "autoBlake", label: "PQA-Automated Blake2", color: "#c92a2a", profiles: ["PQA-Automated Blake2"] },
];

const cards = {
  eoa: document.querySelector("#card-eoa"),
  std: document.querySelector("#card-std"),
  auto: document.querySelector("#card-auto"),
  stdBlake: document.querySelector("#card-std-blake"),
  autoBlake: document.querySelector("#card-auto-blake"),
};

const PROFILES = {
  eoa: "EOA",
  std: "PQA-Standard base",
  auto: "PQA-Automated base",
  stdBlake: "PQA-Standard Blake2",
  autoBlake: "PQA-Automated Blake2",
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
  selectedPoint: "",
  lastRun: null,
  lastConfig: null,
  walletAddress: "",
  walletName: "",
  walletIcon: "",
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

async function fetchHistory() {
  const params = new URLSearchParams({ all: "1" });
  if (state.filter !== "all") params.set("end", state.filter);
  const response = await fetch("api/history?" + params.toString(), { cache: "no-store" });
  if (!response.ok) throw new Error("Could not load history");
  return response.json();
}

async function loadHistory() {
  const seq = ++state.historySeq;
  const data = await fetchHistory();
  if (seq !== state.historySeq) return;
  state.history = Array.isArray(data.records) ? data.records : [];
  state.historyTotal = data.total || 0;
  state.participants = data.participants || 0;
  renderStats();
  renderHistory();
}

async function reloadLoadedHistory() {
  await loadHistory();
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
    stdBlake: state.lastRun ? state.lastRun.stdBlake : "",
    autoBlake: state.lastRun ? state.lastRun.autoBlake : "",
    device: simpleDeviceLine(config),
    img: "6",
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

function parseElapsedMs(value) {
  const text = displayElapsed(value).trim();
  let match = text.match(/^([\d.]+)\s*ms$/i);
  if (match) return Number(match[1]);
  match = text.match(/^([\d.]+)\s*s$/i);
  if (match) return Number(match[1]) * 1000;
  match = text.match(/^(\d+)\s*min\s+([\d.]+)\s*s$/i);
  if (match) return Number(match[1]) * 60000 + Number(match[2]) * 1000;
  match = text.match(/^([\d.]+)\s*秒$/);
  if (match) return Number(match[1]) * 1000;
  return null;
}

function seriesFor(profile) {
  const name = displayValue(profile);
  return CHART_SERIES.find((series) => series.profiles.includes(profile) || series.profiles.includes(name)) || null;
}

function formatTick(ms) {
  if (ms < 1000) return (ms < 10 ? ms.toFixed(1) : Math.round(ms)) + " ms";
  if (ms < 60000) {
    const seconds = ms / 1000;
    return (seconds >= 10 ? seconds.toFixed(0) : seconds.toFixed(seconds < 1 ? 2 : 1)) + " s";
  }
  const minutes = ms / 60000;
  return (minutes >= 10 ? minutes.toFixed(0) : minutes.toFixed(1)) + " min";
}

function logTicks(minMs, maxMs) {
  const ticks = [];
  const start = Math.floor(Math.log10(Math.max(minMs, 0.1)));
  const end = Math.ceil(Math.log10(Math.max(maxMs, minMs)));
  for (let exp = start; exp <= end; exp += 1) {
    [1, 2, 5].forEach((base) => {
      const value = base * 10 ** exp;
      if (value >= minMs * 0.98 && value <= maxMs * 1.02) ticks.push(value);
    });
  }
  return ticks.length ? ticks : [minMs, maxMs];
}

function pointConfigRows(row, series) {
  const config = historyConfiguration(row);
  return [
    ["Account", series ? series.label : displayValue(row.profile)],
    ["Generation time", displayElapsed(row.elapsed) || "—"],
    ["Result", displayValue(row.result) || "—"],
    ["Device", displayValue(row.end) || "—"],
    ["Configuration", [config.model, config.details].filter(Boolean).join(" · ") || "—"],
    ["Model or chip", row.modelOrChip || "—"],
    ["Processor", row.processor || "—"],
    ["Cores", row.cores || "—"],
    ["Logical cores", row.logicalCores || "—"],
    ["Memory", row.memory || row.memoryTier || "—"],
    ["Architecture", row.architecture || "—"],
    ["OS", row.os || "—"],
    ["Browser", row.browser || "—"],
    ["Environment", displayValue(row.environment) || "—"],
    ["Recorded", formatStoredTime(row.time)],
  ];
}

function fillPointDetail(target, row, series) {
  target.replaceChildren();
  const title = document.createElement("strong");
  title.textContent = (series ? series.label : displayValue(row.profile)) + " · " + (displayElapsed(row.elapsed) || "—");
  target.append(title);
  const list = document.createElement("dl");
  pointConfigRows(row, series).forEach(([label, value]) => {
    const item = document.createElement("div");
    const dt = document.createElement("dt");
    const dd = document.createElement("dd");
    dt.textContent = label;
    dd.textContent = value == null || value === "" ? "—" : String(value);
    item.append(dt, dd);
    list.append(item);
  });
  target.append(list);
}

function showPointDetail(row, series) {
  historyPoint.hidden = false;
  fillPointDetail(historyPoint, row, series);
}

function placeTooltip(event, row, series) {
  const config = historyConfiguration(row);
  historyTooltip.replaceChildren();
  const title = document.createElement("strong");
  title.textContent = (series ? series.label : displayValue(row.profile)) + " · " + (displayElapsed(row.elapsed) || "—");
  const details = document.createElement("span");
  details.textContent = [config.model, config.details, displayValue(row.end)].filter(Boolean).join(" · ");
  historyTooltip.append(title, details);
  historyTooltip.hidden = false;
  const bounds = historyChartWrap.getBoundingClientRect();
  const width = historyTooltip.offsetWidth || 240;
  const height = historyTooltip.offsetHeight || 180;
  let left = event.clientX - bounds.left + 14;
  let top = event.clientY - bounds.top + 14;
  if (left + width > bounds.width - 8) left = event.clientX - bounds.left - width - 12;
  if (top + height > bounds.height - 8) top = Math.max(8, event.clientY - bounds.top - height - 12);
  historyTooltip.style.left = Math.max(8, left) + "px";
  historyTooltip.style.top = Math.max(8, top) + "px";
}

function chartPoints() {
  return state.history
    .map((row) => {
      const series = seriesFor(row.profile);
      const elapsed = parseElapsedMs(row.elapsed);
      const time = new Date(row.time).getTime();
      if (!series || elapsed == null || !Number.isFinite(elapsed) || elapsed <= 0 || Number.isNaN(time)) return null;
      return { row, series, elapsed, time };
    })
    .filter(Boolean)
    .sort((a, b) => a.time - b.time || String(a.row.id).localeCompare(String(b.row.id)));
}

function renderLegend() {
  historyLegend.replaceChildren();
  CHART_SERIES.forEach((series) => {
    const item = document.createElement("span");
    item.className = "history-legend-item";
    const swatch = document.createElement("i");
    swatch.style.background = series.color;
    item.append(swatch, document.createTextNode(series.label));
    historyLegend.append(item);
  });
}

function renderHistory() {
  renderLegend();
  const points = chartPoints();
  historyEmpty.hidden = points.length > 0;
  historyChart.replaceChildren();
  historyTooltip.hidden = true;
  if (!points.length) {
    historyPoint.hidden = true;
    return;
  }

  const width = Math.max(320, historyChart.clientWidth || 920);
  const height = width < 560 ? 340 : 420;
  const pad = { left: width < 560 ? 58 : 72, right: 18, top: 18, bottom: 52 };
  const plotW = width - pad.left - pad.right;
  const plotH = height - pad.top - pad.bottom;
  const times = points.map((point) => point.time);
  const values = points.map((point) => point.elapsed);
  let minTime = Math.min(...times);
  let maxTime = Math.max(...times);
  if (minTime === maxTime) {
    minTime -= 60 * 1000;
    maxTime += 60 * 1000;
  }
  const minMs = Math.max(0.1, Math.min(...values) / 1.6);
  const maxMs = Math.max(...values) * 1.6;
  const logMin = Math.log10(minMs);
  const logMax = Math.log10(maxMs);
  const xOf = (time) => pad.left + ((time - minTime) / (maxTime - minTime)) * plotW;
  const yOf = (ms) => pad.top + (1 - (Math.log10(ms) - logMin) / (logMax - logMin)) * plotH;

  const svg = document.createElementNS("http://www.w3.org/2000/svg", "svg");
  svg.setAttribute("viewBox", "0 0 " + width + " " + height);
  svg.setAttribute("width", "100%");
  svg.setAttribute("height", String(height));
  svg.setAttribute("role", "presentation");

  const axis = document.createElementNS(svg.namespaceURI, "g");
  axis.setAttribute("class", "history-axis");
  logTicks(minMs, maxMs).forEach((tick) => {
    const y = yOf(tick);
    const line = document.createElementNS(svg.namespaceURI, "line");
    line.setAttribute("x1", String(pad.left));
    line.setAttribute("x2", String(width - pad.right));
    line.setAttribute("y1", String(y));
    line.setAttribute("y2", String(y));
    axis.append(line);
    const label = document.createElementNS(svg.namespaceURI, "text");
    label.setAttribute("x", String(pad.left - 8));
    label.setAttribute("y", String(y + 4));
    label.setAttribute("text-anchor", "end");
    label.textContent = formatTick(tick);
    axis.append(label);
  });

  const xLabels = [minTime, minTime + (maxTime - minTime) / 2, maxTime];
  xLabels.forEach((time, index) => {
    const label = document.createElementNS(svg.namespaceURI, "text");
    label.setAttribute("x", String(xOf(time)));
    label.setAttribute("y", String(height - 18));
    label.setAttribute("text-anchor", index === 0 ? "start" : index === 2 ? "end" : "middle");
    label.textContent = formatStoredTime(new Date(time).toISOString());
    axis.append(label);
  });

  const yTitle = document.createElementNS(svg.namespaceURI, "text");
  yTitle.setAttribute("class", "history-axis-title");
  yTitle.setAttribute("x", "14");
  yTitle.setAttribute("y", String(pad.top + plotH / 2));
  yTitle.setAttribute("transform", "rotate(-90 14 " + (pad.top + plotH / 2) + ")");
  yTitle.setAttribute("text-anchor", "middle");
  yTitle.textContent = "Generation time";
  axis.append(yTitle);
  svg.append(axis);

  CHART_SERIES.forEach((series) => {
    const group = points.filter((point) => point.series.id === series.id);
    if (group.length > 1) {
      const path = document.createElementNS(svg.namespaceURI, "path");
      path.setAttribute("class", "history-line");
      path.setAttribute("fill", "none");
      path.setAttribute("stroke", series.color);
      path.setAttribute(
        "d",
        group.map((point, index) => (index ? "L" : "M") + xOf(point.time).toFixed(2) + " " + yOf(point.elapsed).toFixed(2)).join(" "),
      );
      svg.append(path);
    }
    group.forEach((point) => {
      const marker = document.createElementNS(svg.namespaceURI, "circle");
      const selected = state.selectedPoint === point.row.id;
      marker.setAttribute("class", "history-dot" + (selected ? " is-selected" : "") + (displayValue(point.row.result) === "Failed" ? " is-failed" : ""));
      marker.setAttribute("cx", String(xOf(point.time)));
      marker.setAttribute("cy", String(yOf(point.elapsed)));
      marker.setAttribute("r", selected ? "7" : "5.5");
      marker.setAttribute("fill", displayValue(point.row.result) === "Failed" ? "#fff" : series.color);
      marker.setAttribute("stroke", series.color);
      marker.setAttribute("tabindex", "0");
      marker.setAttribute(
        "aria-label",
        series.label + ", " + displayElapsed(point.row.elapsed) + ", " + historyConfiguration(point.row).model,
      );
      const open = (event) => {
        state.selectedPoint = point.row.id;
        showPointDetail(point.row, point.series);
        historyTooltip.hidden = true;
        svg.querySelectorAll(".history-dot").forEach((dot) => {
          dot.classList.remove("is-selected");
          dot.setAttribute("r", "5.5");
        });
        marker.classList.add("is-selected");
        marker.setAttribute("r", "7");
      };
      marker.addEventListener("pointerenter", (event) => placeTooltip(event, point.row, point.series));
      marker.addEventListener("pointermove", (event) => placeTooltip(event, point.row, point.series));
      marker.addEventListener("pointerleave", () => {
        historyTooltip.hidden = true;
      });
      marker.addEventListener("click", (event) => open(event));
      marker.addEventListener("focus", () => {
        state.selectedPoint = point.row.id;
        showPointDetail(point.row, point.series);
      });
      marker.addEventListener("keydown", (event) => {
        if (event.key === "Enter" || event.key === " ") {
          event.preventDefault();
          open();
        }
      });
      svg.append(marker);
    });
  });

  historyChart.append(svg);
  const selected = points.find((point) => point.row.id === state.selectedPoint);
  if (selected) showPointDetail(selected.row, selected.series);
  else if (!historyPoint.hidden && state.selectedPoint) historyPoint.hidden = true;
}

async function recordResult(kind, result, config) {
  const profile = PROFILES[kind] || "PQA-Automated";
  const response = await fetch("api/history", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({
      ...config,
      profile,
      participantId: participantId(),
      walletAddress: state.walletAddress || "",
      walletName: state.walletName || "",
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

let runConfig = null;
let workerSeq = 0;
const pending = new Map();
const workerUrl = new URL("./worker.js?v=20", import.meta.url);
const coordinator = new Worker(workerUrl);
const poolSize = Math.min(32, Math.max(1, navigator.hardwareConcurrency || 1));
const pool = Array.from({ length: poolSize }, () => new Worker(workerUrl));
let readyWorkers = 0;

function request(worker, payload, transfer) {
  const id = ++workerSeq;
  return new Promise((resolve, reject) => {
    pending.set(id, { resolve, reject });
    worker.postMessage({ ...payload, requestId: id }, transfer || []);
  });
}

function onWorkerMessage(event) {
  const message = event.data;
  if (message.type === "ready") {
    readyWorkers += 1;
    if (readyWorkers === pool.length + 1) {
      state.ready = true;
      if (!state.running) {
        statusEl.textContent = "Click to generate an EOA, then multi-core base and Blake2 post-quantum accounts.";
      }
      updateStartState();
    }
    return;
  }
  if (message.type === "chunk") {
    if (typeof message.onChunk === "function") message.onChunk(message.count);
    const waiter = pending.get(message.jobId);
    if (waiter && waiter.onChunk) waiter.onChunk(message.count);
    return;
  }
  if (message.type === "error") {
    const waiter = pending.get(message.requestId);
    if (waiter) {
      pending.delete(message.requestId);
      waiter.reject(new Error(message.message));
    }
    return;
  }
  const waiter = pending.get(message.requestId);
  if (!waiter) return;
  if (message.type === "leaves" || message.type === "eoa" || message.type === "prepared" || message.type === "finished") {
    pending.delete(message.requestId);
    waiter.resolve(message);
  }
}

function onWorkerError() {
  state.ready = false;
  statusEl.textContent = "Could not load the generation program.";
  updateStartState();
}

coordinator.onmessage = onWorkerMessage;
coordinator.onerror = onWorkerError;
pool.forEach((worker) => {
  worker.onmessage = onWorkerMessage;
  worker.onerror = onWorkerError;
});

function randomSeed() {
  const seed = new Uint8Array(32);
  crypto.getRandomValues(seed);
  return seed;
}

function showResult(kind, result) {
  const card = cards[kind];
  setField(card, "time", formatTime(result.elapsed));
  setField(card, "result", result.ok ? "Success" : "Failed");
  setField(card, "id", shortId(result.id), result.id);
  if (!state.lastRun) state.lastRun = { eoa: "—", std: "—", auto: "—", stdBlake: "—", autoBlake: "—" };
  state.lastRun[kind] = formatTime(result.elapsed);
  return recordResult(kind, result, runConfig);
}

async function generateParallel(kindName, hashKind, b, label) {
  const seed = randomSeed();
  const started = performance.now();
  const prepared = await request(coordinator, { type: "prepare", seed, kind: hashKind, b });
  const total = 1 << b;
  const threads = Math.min(pool.length, total);
  const leaves = new Uint8Array(total * 18);
  let done = 0;
  statusEl.textContent = "Generating " + label + " 0% · " + threads + " cores";
  const jobs = [];
  for (let index = 0; index < threads; index += 1) {
    const start = Math.floor((total * index) / threads);
    const end = Math.floor((total * (index + 1)) / threads);
    const jobId = ++workerSeq;
    jobs.push(new Promise((resolve, reject) => {
      pending.set(jobId, {
        resolve,
        reject,
        onChunk(count) {
          done += count;
          const percent = Math.floor((done / total) * 100);
          statusEl.textContent = "Generating " + label + " " + percent + "% · " + threads + " cores";
        },
      });
      pool[index].postMessage({
        type: "leaves",
        requestId: jobId,
        jobId,
        seed,
        p: prepared.p,
        kind: hashKind,
        start,
        end,
      });
    }));
  }
  const parts = await Promise.all(jobs);
  parts.forEach((part) => {
    leaves.set(part.bytes, part.start * 18);
  });
  const finished = await request(coordinator, {
    type: "finish",
    seed,
    p: prepared.p,
    kind: hashKind,
    b,
    leaves,
  });
  return {
    ok: finished.ok,
    elapsed: performance.now() - started,
    id: finished.id,
  };
}

async function runGeneration() {
  statusEl.textContent = "Generating EOA";
  const eoa = await request(coordinator, { type: "eoa", seed: randomSeed() });
  await showResult("eoa", eoa);

  const steps = [
    ["std", 0, 10, "PQA-Standard base"],
    ["auto", 0, 18, "PQA-Automated base"],
    ["stdBlake", 1, 10, "PQA-Standard Blake2"],
    ["autoBlake", 1, 18, "PQA-Automated Blake2"],
  ];
  for (const [kind, hashKind, b, label] of steps) {
    statusEl.textContent = "Generating " + label;
    const result = await generateParallel(kind, hashKind, b, label);
    await showResult(kind, result);
  }
  state.running = false;
  statusEl.textContent = "Generation complete. Records have been saved to history.";
  sharePanel.hidden = false;
  prepareShareImage();
  updateStartState();
}

function shortAddress(address) {
  if (!address || address.length < 12) return address || "";
  return address.slice(0, 6) + "…" + address.slice(-4);
}

function validAddress(address) {
  return /^0x[0-9a-fA-F]{40}$/.test(String(address || "").trim());
}

const WALLET_LOGOS = [
  [/metamask/i, "wallets/metamask.svg"],
  [/okx|okex/i, "wallets/okx.svg"],
  [/coinbase/i, "wallets/coinbase.svg"],
  [/rabby/i, "wallets/rabby.svg"],
  [/trust/i, "wallets/trust.svg"],
  [/brave/i, "wallets/brave.svg"],
  [/binance/i, "wallets/binance.svg"],
  [/bitget|bitkeep/i, "wallets/bitget.svg"],
  [/tokenpocket|token pocket/i, "wallets/tokenpocket.svg"],
  [/phantom/i, "wallets/phantom.svg"],
];

function safeIcon(icon) {
  const value = String(icon || "").trim();
  if (value.startsWith("data:image/") || value.startsWith("https://") || value.startsWith("wallets/")) return value;
  return "";
}

function knownLogo(name) {
  const found = WALLET_LOGOS.find(([pattern]) => pattern.test(String(name || "")));
  return found ? found[1] : "";
}

function fallbackMark(name) {
  const mark = document.createElement("span");
  mark.className = "wallet-logo wallet-logo-fallback";
  mark.textContent = String(name || "W").trim().slice(0, 1).toUpperCase() || "W";
  return mark;
}

function walletMark(name, icon) {
  const img = document.createElement("img");
  img.className = "wallet-logo";
  img.alt = "";
  img.src = safeIcon(icon) || knownLogo(name) || "wallets/wallet.svg";
  img.addEventListener("error", () => {
    const fallback = knownLogo(name) || "wallets/wallet.svg";
    if (!img.dataset.fallback) {
      img.dataset.fallback = "1";
      img.src = fallback;
      return;
    }
    img.replaceWith(fallbackMark(name));
  });
  return img;
}

function providerName(provider, fallback) {
  if (!provider) return fallback || "Wallet";
  if (provider.isRabby) return "Rabby";
  if (provider.isOkxWallet || provider.isOKExWallet) return "OKX Wallet";
  if (provider.isCoinbaseWallet) return "Coinbase Wallet";
  if (provider.isTrust || provider.isTrustWallet) return "Trust Wallet";
  if (provider.isBraveWallet) return "Brave Wallet";
  if (provider.isPhantom) return "Phantom";
  if (provider.isBinance) return "Binance Wallet";
  if (provider.isBitKeep || provider.isBitget) return "Bitget Wallet";
  if (provider.isTokenPocket) return "TokenPocket";
  if (provider.isMetaMask) return "MetaMask";
  return fallback || "Injected wallet";
}

function renderWalletButton() {
  walletBtn.replaceChildren();
  walletBtn.append(walletMark(state.walletAddress ? state.walletName : "Wallet", state.walletAddress ? state.walletIcon : "wallets/wallet.svg"));
  const label = document.createElement("span");
  if (state.walletAddress) {
    label.textContent = shortAddress(state.walletAddress);
    walletBtn.classList.add("is-connected");
    walletBtn.title = (state.walletName ? state.walletName + " · " : "") + state.walletAddress;
    walletBtn.setAttribute("aria-label", "Connected wallet " + state.walletAddress);
  } else {
    label.textContent = "Connect wallet";
    walletBtn.classList.remove("is-connected");
    walletBtn.removeAttribute("title");
    walletBtn.setAttribute("aria-label", "Connect wallet");
  }
  walletBtn.append(label);
}

function saveWallet(address, name, icon) {
  state.walletAddress = address.toLowerCase();
  state.walletName = name || "Wallet";
  state.walletIcon = safeIcon(icon) || knownLogo(state.walletName) || "";
  localStorage.setItem("public-test-wallet-address", state.walletAddress);
  localStorage.setItem("public-test-wallet-name", state.walletName);
  localStorage.setItem("public-test-wallet-icon", state.walletIcon);
  renderWalletButton();
}

function clearWallet() {
  state.walletAddress = "";
  state.walletName = "";
  state.walletIcon = "";
  localStorage.removeItem("public-test-wallet-address");
  localStorage.removeItem("public-test-wallet-name");
  localStorage.removeItem("public-test-wallet-icon");
  renderWalletButton();
}

function restoreWallet() {
  const address = localStorage.getItem("public-test-wallet-address") || "";
  if (validAddress(address)) {
    state.walletAddress = address.toLowerCase();
    state.walletName = localStorage.getItem("public-test-wallet-name") || "Wallet";
    state.walletIcon = safeIcon(localStorage.getItem("public-test-wallet-icon") || "") || knownLogo(state.walletName);
  }
  renderWalletButton();
}

function rememberProvider(name, provider, id, icon, rdns) {
  if (!provider || typeof provider.request !== "function") return;
  const existing = [...discoveredWallets.values()].find((item) => item.provider === provider);
  if (existing) {
    if (name && (existing.name === "Injected wallet" || existing.name === "Wallet" || /^Wallet \d+$/.test(existing.name))) {
      existing.name = name;
    }
    if (icon && !existing.icon) existing.icon = safeIcon(icon);
    if (rdns && !existing.rdns) existing.rdns = rdns;
    return;
  }
  discoveredWallets.set(id || name || "wallet", { name: name || "Wallet", provider, icon: safeIcon(icon), rdns: rdns || "" });
}

function canonicalWallet(entry) {
  const text = (String(entry.rdns || "") + " " + String(entry.name || "")).toLowerCase();
  if (text.includes("metamask")) return "metamask";
  if (text.includes("okx") || text.includes("okex")) return "okx";
  if (text.includes("coinbase")) return "coinbase";
  if (text.includes("rabby")) return "rabby";
  if (text.includes("trust")) return "trust";
  if (text.includes("brave")) return "brave";
  if (text.includes("binance")) return "binance";
  if (text.includes("bitget") || text.includes("bitkeep")) return "bitget";
  if (text.includes("tokenpocket") || text.includes("token pocket")) return "tokenpocket";
  if (text.includes("phantom")) return "phantom";
  if (entry.rdns) return "rdns:" + String(entry.rdns).toLowerCase();
  return "";
}

function betterWallet(current, next) {
  const score = (entry) => (entry.icon ? 2 : 0) + (entry.rdns ? 1 : 0);
  const winner = score(next) > score(current) ? next : current;
  const other = winner === next ? current : next;
  if (!winner.icon && other.icon) winner.icon = other.icon;
  if (!winner.rdns && other.rdns) winner.rdns = other.rdns;
  if ((winner.name === "Injected wallet" || winner.name === "Wallet" || /^Wallet \d+$/.test(winner.name)) && other.name) {
    winner.name = other.name;
  }
  return winner;
}

function uniqueWallets() {
  const chosen = [];
  [...discoveredWallets.values()].forEach((entry) => {
    const sameProvider = chosen.find((item) => item.provider === entry.provider);
    if (sameProvider) {
      const winner = betterWallet(sameProvider, entry);
      sameProvider.name = winner.name;
      sameProvider.icon = winner.icon;
      sameProvider.rdns = winner.rdns;
      sameProvider.provider = winner.provider;
      return;
    }
    chosen.push(entry);
  });

  const result = [];
  const byRdns = new Map();
  chosen.filter((entry) => entry.rdns).forEach((entry) => {
    const key = String(entry.rdns).toLowerCase();
    if (byRdns.has(key)) {
      const current = byRdns.get(key);
      const winner = betterWallet(current, entry);
      byRdns.set(key, winner);
      const index = result.indexOf(current);
      if (index >= 0) result[index] = winner;
      return;
    }
    byRdns.set(key, entry);
    result.push(entry);
  });

  chosen.filter((entry) => !entry.rdns).forEach((entry) => {
    if (result.some((item) => item.provider === entry.provider)) return;
    const name = String(entry.name || "").toLowerCase();
    const exact = result.find((item) => String(item.name || "").toLowerCase() === name);
    const canonical = canonicalWallet(entry);
    const canonicalMatches = canonical ? result.filter((item) => canonicalWallet(item) === canonical) : [];
    const sameInjected = canonical
      ? result.find((item) => !item.rdns && canonicalWallet(item) === canonical)
      : null;
    const target = exact || (canonicalMatches.length === 1 ? canonicalMatches[0] : null) || sameInjected;
    if (target) {
      const winner = betterWallet(target, entry);
      const index = result.indexOf(target);
      if (index >= 0) result[index] = winner;
      return;
    }
    result.push(entry);
  });
  return result;
}

function collectWallets() {
  if (!(window.ethereum && Array.isArray(window.ethereum.providers) && window.ethereum.providers.length)) {
    rememberProvider(providerName(window.ethereum, "Injected wallet"), window.ethereum, "injected");
  }
  if (window.ethereum && Array.isArray(window.ethereum.providers)) {
    window.ethereum.providers.forEach((provider, index) => {
      rememberProvider(providerName(provider, "Wallet " + (index + 1)), provider, "injected-" + index);
    });
  }
  rememberProvider("OKX Wallet", window.okxwallet, "okx");
  rememberProvider("Binance Wallet", window.BinanceChain, "binance");
  rememberProvider("Coinbase Wallet", window.coinbaseWalletExtension, "coinbase");
  rememberProvider("Bitget Wallet", window.bitkeep && window.bitkeep.ethereum, "bitkeep");
  rememberProvider("TokenPocket", window.tokenpocket && window.tokenpocket.ethereum, "tokenpocket");
  rememberProvider("Phantom", window.phantom && window.phantom.ethereum, "phantom");
  return uniqueWallets();
}

window.addEventListener("eip6963:announceProvider", (event) => {
  const detail = event.detail;
  if (!detail || !detail.provider) return;
  const info = detail.info || {};
  rememberProvider(info.name || providerName(detail.provider), detail.provider, info.uuid || info.rdns || detail.provider, info.icon, info.rdns);
  if (!walletModal.hidden) renderWalletChoices(collectWallets());
});
window.dispatchEvent(new Event("eip6963:requestProvider"));

async function connectProvider(entry) {
  const accounts = await entry.provider.request({ method: "eth_requestAccounts" });
  const address = Array.isArray(accounts) ? accounts[0] : "";
  if (!validAddress(address)) throw new Error("The wallet did not return an address.");
  saveWallet(address, entry.name, entry.icon);
  if (entry.provider.on) {
    entry.provider.on("accountsChanged", (next) => {
      if (Array.isArray(next) && validAddress(next[0])) saveWallet(next[0], entry.name, entry.icon);
      else clearWallet();
    });
  }
  return address;
}

function setWalletStatus(text) {
  walletModalStatus.textContent = text || "";
}

function closeWalletModal(result) {
  walletModal.hidden = true;
  walletChoices.hidden = true;
  walletManual.hidden = true;
  walletSaveBtn.hidden = true;
  setWalletStatus("");
  const pending = walletPrompt;
  walletPrompt = null;
  if (pending) pending(result);
}

function renderWalletChoices(wallets) {
  walletChoices.replaceChildren();
  wallets.forEach((entry) => {
    const button = document.createElement("button");
    button.type = "button";
    button.className = "wallet-choice";
    const name = document.createElement("span");
    name.className = "wallet-choice-name";
    name.textContent = entry.name;
    const hint = document.createElement("span");
    hint.className = "wallet-choice-hint";
    hint.textContent = "Connect";
    button.append(walletMark(entry.name, entry.icon), name, hint);
    button.addEventListener("click", async () => {
      setWalletStatus("");
      try {
        await connectProvider(entry);
        closeWalletModal(true);
      } catch (error) {
        setWalletStatus(error && error.code === 4001 ? "Wallet connection was cancelled." : (error && error.message) || "Could not connect the wallet.");
      }
    });
    walletChoices.append(button);
  });
  walletChoices.hidden = wallets.length === 0;
  if (wallets.length) {
    walletManual.hidden = true;
    walletSaveBtn.hidden = true;
    walletConnectBtn.hidden = true;
  }
}

function renderConnectedSummary() {
  const box = document.querySelector("#wallet-connected");
  if (!box) return;
  box.replaceChildren();
  box.hidden = !state.walletAddress;
  if (!state.walletAddress) return;
  box.append(walletMark(state.walletName, state.walletIcon));
  const text = document.createElement("div");
  const name = document.createElement("strong");
  name.textContent = state.walletName || "Wallet";
  const address = document.createElement("span");
  address.textContent = state.walletAddress;
  text.append(name, address);
  box.append(text);
}

async function revealWallets() {
  window.dispatchEvent(new Event("eip6963:requestProvider"));
  await new Promise((resolve) => setTimeout(resolve, 180));
  if (walletModal.hidden) return;
  const wallets = collectWallets();
  if (wallets.length) {
    renderWalletChoices(wallets);
    walletModalCopy.textContent = state.walletAddress
      ? "Choose a wallet to leave an address for potential incentives."
      : "Choose a wallet to leave an address for potential incentives. You can connect any wallet.";
    return;
  }
  walletConnectBtn.hidden = false;
}

async function connectAnyWallet() {
  window.dispatchEvent(new Event("eip6963:requestProvider"));
  await new Promise((resolve) => setTimeout(resolve, 180));
  const wallets = collectWallets();
  setWalletStatus("");
  if (wallets.length) {
    renderWalletChoices(wallets);
    walletModalCopy.textContent = "Choose a wallet to leave an address for potential incentives.";
    return false;
  }
  walletManual.hidden = false;
  walletSaveBtn.hidden = false;
  walletModalCopy.textContent = walletSkipBtn.hidden
    ? "No wallet was found in this browser. You can enter an address."
    : "No wallet was found in this browser. You can enter an address, or continue without one.";
  setWalletStatus("No wallet was found in this browser.");
  return false;
}

function openWalletModal(mode) {
  walletModal.hidden = false;
  walletChoices.hidden = true;
  walletManual.hidden = true;
  walletSaveBtn.hidden = true;
  walletConnectBtn.hidden = false;
  walletConnectBtn.textContent = "Connect wallet";
  setWalletStatus("");
  walletAddressInput.value = "";
  if (mode === "start") {
    walletModalTitle.textContent = "Leave an address?";
    walletModalCopy.textContent = "Would you like to leave an address to receive potential incentives? You can connect any wallet.";
    walletSkipBtn.hidden = false;
    walletCancelBtn.hidden = true;
    walletDisconnectBtn.hidden = true;
  } else {
    walletModalTitle.textContent = state.walletAddress ? "Wallet address" : "Connect wallet";
    walletModalCopy.textContent = state.walletAddress
      ? "This address is saved for potential incentives."
      : "Connect any wallet to leave an address for potential incentives.";
    walletSkipBtn.hidden = true;
    walletCancelBtn.hidden = false;
    walletDisconnectBtn.hidden = !state.walletAddress;
    if (state.walletAddress) walletConnectBtn.textContent = "Connect a different wallet";
  }
  renderConnectedSummary();
  revealWallets();
  return new Promise((resolve) => {
    walletPrompt = resolve;
  });
}

async function askIncentiveAddress() {
  if (state.walletAddress) return true;
  return openWalletModal("start");
}

function beginGeneration() {
  state.running = true;
  state.lastRun = null;
  state.lastConfig = null;
  sharePanel.hidden = true;
  runConfig = snapshotConfig();
  state.lastConfig = runConfig;
  resetCards();
  updateStartState();
  statusEl.textContent = "Generating EOA";
  runGeneration().catch((error) => {
    state.running = false;
    statusEl.textContent = "Generation failed: " + (error && error.message ? error.message : String(error));
    updateStartState();
  });
}

shareBtn.addEventListener("click", () => {
  shareOnX();
});

walletBtn.addEventListener("click", () => {
  if (state.running) return;
  openWalletModal("button");
});

walletConnectBtn.addEventListener("click", async () => {
  try {
    const connected = await connectAnyWallet();
    if (connected) closeWalletModal(true);
  } catch (error) {
    setWalletStatus(error && error.code === 4001 ? "Wallet connection was cancelled." : (error && error.message) || "Could not connect the wallet.");
  }
});

walletSaveBtn.addEventListener("click", () => {
  const address = walletAddressInput.value.trim();
  if (!validAddress(address)) {
    setWalletStatus("Enter a valid address.");
    return;
  }
  saveWallet(address, "Entered address", "wallets/wallet.svg");
  closeWalletModal(true);
});

walletSkipBtn.addEventListener("click", () => {
  closeWalletModal(true);
});

walletDisconnectBtn.addEventListener("click", () => {
  clearWallet();
  closeWalletModal(false);
});

walletCancelBtn.addEventListener("click", () => {
  closeWalletModal(false);
});

walletModal.addEventListener("click", (event) => {
  if (event.target === walletModal && !walletSkipBtn.hidden) return;
  if (event.target === walletModal) closeWalletModal(false);
});

startBtn.addEventListener("click", async () => {
  if (!state.ready || state.running || !configComplete()) return;
  const proceed = await askIncentiveAddress();
  if (!proceed) return;
  beginGeneration();
});

restoreWallet();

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
    state.selectedPoint = "";
    historyPoint.hidden = true;
    loadHistory().catch(() => {
      statusEl.textContent = "Could not load history";
    });
  });
});

let chartResizeTimer = 0;
window.addEventListener("resize", () => {
  window.clearTimeout(chartResizeTimer);
  chartResizeTimer = window.setTimeout(() => renderHistory(), 120);
});

startBtn.disabled = true;
statusEl.textContent = "Preparing the generation program…";
renderHistory();
loadHistory().catch(() => {
  statusEl.textContent = "Could not load history";
});
watchHistory();
detect();
coordinator.postMessage({ type: "init", role: "coordinator" });
pool.forEach((worker) => worker.postMessage({ type: "init", role: "leaf" }));
