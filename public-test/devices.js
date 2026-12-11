export const IPHONE_MODELS = [
  { id: "iphone-se-2", name: "iPhone SE (2nd generation)", chip: "A13", cores: 6, memory: "3 GB" },
  { id: "iphone-11", name: "iPhone 11", chip: "A13", cores: 6, memory: "4 GB" },
  { id: "iphone-11-pro", name: "iPhone 11 Pro", chip: "A13", cores: 6, memory: "4 GB" },
  { id: "iphone-11-pro-max", name: "iPhone 11 Pro Max", chip: "A13", cores: 6, memory: "4 GB" },
  { id: "iphone-se-3", name: "iPhone SE (3rd generation)", chip: "A15", cores: 6, memory: "4 GB" },
  { id: "iphone-12-mini", name: "iPhone 12 mini", chip: "A14", cores: 6, memory: "4 GB" },
  { id: "iphone-12", name: "iPhone 12", chip: "A14", cores: 6, memory: "4 GB" },
  { id: "iphone-12-pro", name: "iPhone 12 Pro", chip: "A14", cores: 6, memory: "6 GB" },
  { id: "iphone-12-pro-max", name: "iPhone 12 Pro Max", chip: "A14", cores: 6, memory: "6 GB" },
  { id: "iphone-13-mini", name: "iPhone 13 mini", chip: "A15", cores: 6, memory: "4 GB" },
  { id: "iphone-13", name: "iPhone 13", chip: "A15", cores: 6, memory: "4 GB" },
  { id: "iphone-13-pro", name: "iPhone 13 Pro", chip: "A15", cores: 6, memory: "6 GB" },
  { id: "iphone-13-pro-max", name: "iPhone 13 Pro Max", chip: "A15", cores: 6, memory: "6 GB" },
  { id: "iphone-14", name: "iPhone 14", chip: "A15", cores: 6, memory: "6 GB" },
  { id: "iphone-14-plus", name: "iPhone 14 Plus", chip: "A15", cores: 6, memory: "6 GB" },
  { id: "iphone-14-pro", name: "iPhone 14 Pro", chip: "A16", cores: 6, memory: "6 GB" },
  { id: "iphone-14-pro-max", name: "iPhone 14 Pro Max", chip: "A16", cores: 6, memory: "6 GB" },
  { id: "iphone-15", name: "iPhone 15", chip: "A16", cores: 6, memory: "6 GB" },
  { id: "iphone-15-plus", name: "iPhone 15 Plus", chip: "A16", cores: 6, memory: "6 GB" },
  { id: "iphone-15-pro", name: "iPhone 15 Pro", chip: "A17 Pro", cores: 6, memory: "8 GB" },
  { id: "iphone-15-pro-max", name: "iPhone 15 Pro Max", chip: "A17 Pro", cores: 6, memory: "8 GB" },
  { id: "iphone-16e", name: "iPhone 16e", chip: "A18", cores: 6, memory: "8 GB" },
  { id: "iphone-16", name: "iPhone 16", chip: "A18", cores: 6, memory: "8 GB" },
  { id: "iphone-16-plus", name: "iPhone 16 Plus", chip: "A18", cores: 6, memory: "8 GB" },
  { id: "iphone-16-pro", name: "iPhone 16 Pro", chip: "A18 Pro", cores: 6, memory: "8 GB" },
  { id: "iphone-16-pro-max", name: "iPhone 16 Pro Max", chip: "A18 Pro", cores: 6, memory: "8 GB" },
  { id: "iphone-17e", name: "iPhone 17e", chip: "A19", cores: 6, memory: "8 GB" },
  { id: "iphone-17", name: "iPhone 17", chip: "A19", cores: 6, memory: "8 GB" },
  { id: "iphone-air", name: "iPhone Air", chip: "A19 Pro", cores: 6, memory: "12 GB" },
  { id: "iphone-17-pro", name: "iPhone 17 Pro", chip: "A19 Pro", cores: 6, memory: "12 GB" },
  { id: "iphone-17-pro-max", name: "iPhone 17 Pro Max", chip: "A19 Pro", cores: 6, memory: "12 GB" },
  { id: "iphone-18-pro", name: "iPhone 18 Pro", chip: "A20 Pro", cores: 6, memory: "12 GB" },
  { id: "iphone-18-pro-max", name: "iPhone 18 Pro Max", chip: "A20 Pro", cores: 6, memory: "12 GB" },
  { id: "iphone-duo", name: "iPhone Duo", chip: "A20 Pro", cores: 6, memory: "12 GB" },
  { id: "other", name: "Other model", chip: "", cores: "", memory: "" },
];

export const IPAD_MODELS = [
  { id: "ipad-10", name: "iPad (10th generation)", chip: "A14", cores: 6, memory: "4 GB" },
  { id: "ipad-air-5", name: "iPad Air (5th generation)", chip: "M1", cores: 8, memory: "8 GB" },
  { id: "ipad-air-m2", name: "iPad Air (M2)", chip: "M2", cores: 8, memory: "8 GB" },
  { id: "ipad-pro-m2", name: "iPad Pro (M2)", chip: "M2", cores: 8, memory: "8 GB" },
  { id: "ipad-pro-m4", name: "iPad Pro (M4)", chip: "M4", cores: 9, memory: "8 GB" },
  { id: "ipad-mini-6", name: "iPad mini (6th generation)", chip: "A15", cores: 6, memory: "4 GB" },
];

// names are matched longest-first against the detected Android model string.
export const ANDROID_MODELS = [
  { names: ["pixel 9 pro xl", "pixel 9 pro", "pixel 9"], chip: "Tensor G4", cores: 8, memory: ["16 GB"] },
  { names: ["pixel 9 pro fold"], chip: "Tensor G4", cores: 8, memory: ["16 GB"] },
  { names: ["pixel 8 pro"], chip: "Tensor G3", cores: 9, memory: ["12 GB"] },
  { names: ["pixel 8a"], chip: "Tensor G3", cores: 9, memory: ["8 GB"] },
  { names: ["pixel 8"], chip: "Tensor G3", cores: 9, memory: ["8 GB"] },
  { names: ["pixel 7 pro"], chip: "Tensor G2", cores: 8, memory: ["12 GB"] },
  { names: ["pixel 7a"], chip: "Tensor G2", cores: 8, memory: ["8 GB"] },
  { names: ["pixel 7"], chip: "Tensor G2", cores: 8, memory: ["8 GB"] },
  { names: ["pixel 6 pro"], chip: "Tensor", cores: 8, memory: ["12 GB"] },
  { names: ["pixel 6a"], chip: "Tensor", cores: 8, memory: ["6 GB"] },
  { names: ["pixel 6"], chip: "Tensor", cores: 8, memory: ["8 GB"] },
  { names: ["sm-s938", "galaxy s25 ultra"], chip: "Snapdragon 8 Elite", cores: 8, memory: ["12 GB"] },
  { names: ["sm-s936", "galaxy s25+", "galaxy s25 plus"], chip: "Snapdragon 8 Elite", cores: 8, memory: ["12 GB"] },
  { names: ["sm-s931", "galaxy s25"], chip: "Snapdragon 8 Elite", cores: 8, memory: ["12 GB"] },
  { names: ["sm-s928", "galaxy s24 ultra"], chip: "Snapdragon 8 Gen 3", cores: 8, memory: ["12 GB"] },
  { names: ["sm-s926", "galaxy s24+", "galaxy s24 plus"], chip: "Snapdragon 8 Gen 3", cores: 8, memory: ["12 GB"] },
  { names: ["sm-s921", "galaxy s24"], chip: "Snapdragon 8 Gen 3", cores: 8, memory: ["8 GB"] },
  { names: ["sm-s918", "galaxy s23 ultra"], chip: "Snapdragon 8 Gen 2", cores: 8, memory: ["8 GB", "12 GB"] },
  { names: ["sm-s916", "galaxy s23+", "galaxy s23 plus"], chip: "Snapdragon 8 Gen 2", cores: 8, memory: ["8 GB"] },
  { names: ["sm-s911", "galaxy s23"], chip: "Snapdragon 8 Gen 2", cores: 8, memory: ["8 GB"] },
  { names: ["sm-s908", "galaxy s22 ultra"], chip: "Snapdragon 8 Gen 1", cores: 8, memory: ["8 GB", "12 GB"] },
  { names: ["sm-s901", "galaxy s22"], chip: "Snapdragon 8 Gen 1", cores: 8, memory: ["8 GB"] },
  { names: ["sm-a556", "galaxy a55"], chip: "Exynos 1480", cores: 8, memory: ["8 GB"] },
  { names: ["sm-a546", "galaxy a54"], chip: "Exynos 1380", cores: 8, memory: ["8 GB"] },
  { names: ["2211133c", "xiaomi 13"], chip: "Snapdragon 8 Gen 2", cores: 8, memory: ["8 GB", "12 GB"] },
  { names: ["23127pn0cc", "xiaomi 14"], chip: "Snapdragon 8 Gen 3", cores: 8, memory: ["8 GB", "12 GB", "16 GB"] },
  { names: ["24129pn74c", "xiaomi 15"], chip: "Snapdragon 8 Elite", cores: 8, memory: ["12 GB", "16 GB"] },
  { names: ["cph2581", "oneplus 12"], chip: "Snapdragon 8 Gen 3", cores: 8, memory: ["12 GB", "16 GB"] },
  { names: ["cph2449", "oneplus 11"], chip: "Snapdragon 8 Gen 2", cores: 8, memory: ["8 GB", "16 GB"] },
  { names: ["v2309a", "vivo x100"], chip: "Dimensity 9300", cores: 8, memory: ["12 GB", "16 GB"] },
  { names: ["pjd110", "oppo find x7"], chip: "Dimensity 9300", cores: 8, memory: ["12 GB", "16 GB"] },
];

export function lookupAndroid(model) {
  if (!model) return null;
  const key = model.trim().toLowerCase();
  let best = null;
  let bestLen = 0;
  for (const item of ANDROID_MODELS) {
    for (const name of item.names) {
      if (key.includes(name) && name.length > bestLen) {
        best = item;
        bestLen = name.length;
      }
    }
  }
  return best;
}

export function pickAndroidMemory(options, memoryTier) {
  if (!options || options.length === 0) return "";
  if (options.length === 1) return options[0];
  if (memoryTier == null) return "";
  const tier = Number(memoryTier);
  let chosen = options[0];
  let best = Infinity;
  for (const option of options) {
    const gb = Number(option);
    const distance = Math.abs(gb - tier);
    if (distance < best) {
      best = distance;
      chosen = option;
    }
  }
  return chosen;
}
