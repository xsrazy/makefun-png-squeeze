// png-squeeze entry: lossless PNG recompressor (Node 22 stdlib only).
//
// Strategy, per instance:
//   1. Decode the input PNG to raw RGBA.
//   2. Reduce the colour type: palette (<=256 unique colours, three entry
//      orderings tried), grey / grey+alpha (R=G=B), RGB when opaque, RGBA,
//      or grey/RGB with a tRNS key when there is a single transparent value.
//   3. Per form, one pass computes all five PNG filters per row and scores
//      each by sum-of-absolute-values, sum-of-squares and distinct-pair
//      count; the per-row winners plus the fixed None / Paeth forms are kept
//      as candidate filtered streams.
//   4. The best form (screened with zlib level 6) also gets a brute-force
//      pass: each row's filter is chosen by actually deflating the row
//      (level 4, 32 KiB dictionary of the preceding filtered data).
//   5. The winning filtered stream is deflated at level 9 with a few
//      (memLevel, strategy) variants; the smallest file wins.
//   6. Zopfli-lite optimal-parse DEFLATE (inlined below) is tried on the
//      winning stream when the zlib result is large (>= 60 KiB: on the
//      practice set it only ever wins there) and kept only when it beats
//      zlib. The choice is content-only, never wall-clock, so two runs
//      write the same bytes.
// Everything is deterministic: fixed candidate sets, no clock, no randomness.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Only try the optimal-parse encoder when the zlib IDAT is at least this big.
const OPT_MIN_ZLIB = 60000;

// ---------------------------------------------------------------- PNG codec

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

function chunk(out, at, type, data) {
  const view = new DataView(out.buffer, out.byteOffset, out.byteLength);
  view.setUint32(at, data.length);
  out[at + 4] = type.charCodeAt(0);
  out[at + 5] = type.charCodeAt(1);
  out[at + 6] = type.charCodeAt(2);
  out[at + 7] = type.charCodeAt(3);
  out.set(data, at + 8);
  view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
  return at + 12 + data.length;
}

function pngOf(width, height, colourType, plte, trns, idat) {
  let size = 8;
  size += 12 + 13;
  if (plte) size += 12 + plte.length;
  if (trns) size += 12 + trns.length;
  size += 12 + idat.length;
  size += 12;
  const out = new Uint8Array(size);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  const ihdr = new Uint8Array(13);
  const v = new DataView(ihdr.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  ihdr[8] = 8;
  ihdr[9] = colourType;
  at = chunk(out, at, 'IHDR', ihdr);
  if (plte) at = chunk(out, at, 'PLTE', plte);
  if (trns) at = chunk(out, at, 'tRNS', trns);
  at = chunk(out, at, 'IDAT', idat);
  chunk(out, at, 'IEND', new Uint8Array(0));
  return out;
}

const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

// Decode any bit-depth-8, non-interlaced PNG the checker accepts, to RGBA.
function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), colourType: data[9] };
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
  }
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3]; lut[e * 4 + 1] = palette[e * 3 + 1]; lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1]; rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------- analysis

function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true;
  let grey = true;
  const counts = new Map();
  const first = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else { counts.set(c, 1); first.set(c, i); }
      } else counts.set(c, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [...counts.keys()].map((c) => {
      const b = new Uint8Array(Uint32Array.of(c).buffer);
      return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c), first: first.get(c) };
    });
  }
  return { opaque, grey, colours };
}

// Single fully-transparent value usable as a tRNS key, or null.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  const entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    if (order === 'first') return x.first - y.first;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}

function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance', 'first']) forms.push(paletteForm(rgba, colours, order));
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns });
  return forms;
}

// ---------------------------------------------------------------- filtering

// Fill trial[t] (stride bytes, no filter byte) with row `cur` filtered by t.
function filterTrials(cur, prev, bpp, trial) {
  const n = cur.length;
  trial[0].set(cur);
  const t1 = trial[1], t2 = trial[2], t3 = trial[3], t4 = trial[4];
  for (let i = 0; i < n; i++) {
    const left = i >= bpp ? cur[i - bpp] : 0;
    const up = prev === null ? 0 : prev[i];
    t1[i] = cur[i] - left;
    t2[i] = cur[i] - up;
    t3[i] = cur[i] - ((left + up) >> 1);
    const upleft = prev !== null && i >= bpp ? prev[i - bpp] : 0;
    t4[i] = cur[i] - paeth(left, up, upleft);
  }
}

function rowCosts(row) {
  let abs = 0;
  let sq = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    const s = v < 128 ? v : v - 256;
    abs += s < 0 ? -s : s;
    sq += s * s;
  }
  return [abs, sq];
}

function pairsCost(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}

// One pass: all five filters per row, scored three ways. Returns candidate
// filtered streams: per-row min-sum, min-sum-of-squares, min-pairs, plus the
// fixed None and fixed Paeth streams.
function filterCandidates(samples, width, height, bpp) {
  const stride = width * bpp;
  const total = height * (stride + 1);
  const names = ['minsum', 'minsq', 'pairs', 'fixed0', 'fixed4'];
  const out = {};
  for (const name of names) out[name] = new Uint8Array(total);
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride));
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    filterTrials(cur, prev, bpp, trial);
    let bestAbs = Infinity, bestSq = Infinity, bestPairs = Infinity;
    let tAbs = 0, tSq = 0, tPairs = 0;
    for (let t = 0; t < 5; t++) {
      const [a, s] = rowCosts(trial[t]);
      if (a < bestAbs) { bestAbs = a; tAbs = t; }
      if (s < bestSq) { bestSq = s; tSq = t; }
      const p = pairsCost(trial[t], seen, ++stamp);
      if (p < bestPairs) { bestPairs = p; tPairs = t; }
    }
    out.minsum[at] = tAbs;
    out.minsum.set(trial[tAbs], at + 1);
    out.minsq[at] = tSq;
    out.minsq.set(trial[tSq], at + 1);
    out.pairs[at] = tPairs;
    out.pairs.set(trial[tPairs], at + 1);
    out.fixed0[at] = 0;
    out.fixed0.set(cur, at + 1);
    out.fixed4[at] = 4;
    out.fixed4.set(trial[4], at + 1);
  }
  return out;
}

// Brute force: per row, deflate each filtered row (level 4, 32 KiB of the
// preceding filtered data as dictionary) and keep the smallest.
function bruteFilter(samples, width, height, bpp) {
  const stride = width * bpp;
  const total = height * (stride + 1);
  const raw = new Uint8Array(total);
  const trial = Array.from({ length: 5 }, () => {
    const row = new Uint8Array(stride + 1);
    return row;
  });
  const inner = Array.from({ length: 5 }, () => new Uint8Array(stride));
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    filterTrials(cur, prev, bpp, inner);
    for (let t = 0; t < 5; t++) {
      trial[t][0] = t;
      trial[t].set(inner[t], 1);
    }
    const before = raw.subarray(Math.max(0, at - 32768), at);
    const opts = before.length === 0
      ? { level: 4, memLevel: 9 }
      : { level: 4, memLevel: 9, dictionary: before };
    let best = Infinity;
    let type = 0;
    for (let t = 0; t < 5; t++) {
      const cost = deflateSync(trial[t], opts).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------------------------------------------------------------- encode one

const SCREEN = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };
const FINAL_VARIANTS = [
  { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY },
  { level: 9, memLevel: 9, strategy: constants.Z_FILTERED },
  { level: 9, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY },
  { level: 9, memLevel: 9, strategy: constants.Z_RLE },
];

function chunkOverhead(form) {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

function encodeOne(rgba, width, height) {
  const forms = formsOf(rgba);
  // Screen every form x candidate-filter at level 6.
  let best = null; // {form, data, bytes}
  const screened = [];
  for (const form of forms) {
    const cands = filterCandidates(form.samples, width, height, form.bpp);
    const overhead = chunkOverhead(form);
    for (const name of ['minsum', 'minsq', 'pairs', 'fixed0', 'fixed4']) {
      const data = cands[name];
      const bytes = deflateSync(data, SCREEN).length + overhead;
      screened.push({ form, data, bytes, name });
      if (best === null || bytes < best.bytes) best = { form, data, bytes, name };
    }
  }
  // Brute-force filters for the winning form; keep it if it screens better.
  const brute = bruteFilter(best.form.samples, width, height, best.form.bpp);
  const bruteBytes = deflateSync(brute, SCREEN).length + chunkOverhead(best.form);
  if (bruteBytes < best.bytes) best = { form: best.form, data: brute, bytes: bruteBytes, name: 'brute' };
  // Second-best distinct form, if close, also gets a brute pass (cheap insurance
  // when two forms screen within 2%).
  let second = null;
  for (const s of screened) {
    if (s.form !== best.form && (second === null || s.bytes < second.bytes)) second = s;
  }
  if (second !== null && second.bytes < best.bytes * 1.02 && second.form !== best.form) {
    const b2 = bruteFilter(second.form.samples, width, height, second.form.bpp);
    const bb2 = deflateSync(b2, SCREEN).length + chunkOverhead(second.form);
    if (bb2 < best.bytes) best = { form: second.form, data: b2, bytes: bb2, name: 'brute2' };
  }
  // Final deflate: a few level-9 variants on the winning stream, plus the
  // runner-up stream if it was close at level 6.
  const finals = [{ form: best.form, data: best.data }];
  if (second !== null && second.bytes < best.bytes * 1.02) finals.push({ form: second.form, data: second.data });
  let winner = null;
  for (const f of finals) {
    for (const opts of FINAL_VARIANTS) {
      const zlib = deflateSync(f.data, opts);
      const bytes = zlib.length + chunkOverhead(f.form);
      if (winner === null || bytes < winner.bytes) {
        winner = { form: f.form, data: f.data, zlib: new Uint8Array(zlib.buffer, zlib.byteOffset, zlib.length), bytes };
      }
    }
  }
  // Zopfli-lite on the winning stream: only when the zlib IDAT is big enough
  // to be worth it. Kept only when strictly smaller than zlib. Content-only
  // decision (no clock) so two runs write the same bytes.
  if (winner.zlib.length >= OPT_MIN_ZLIB) {
    const opt = optDeflate(winner.data);
    if (opt !== null && opt.length < winner.zlib.length) {
      winner = { form: winner.form, data: winner.data, zlib: opt, bytes: opt.length + chunkOverhead(winner.form) };
    }
  }
  return pngOf(width, height, winner.form.colourType, winner.form.plte, winner.form.trns, winner.zlib);
}

// ---------------------------------------------------------------- zopfli-lite
// Optimal-parse DEFLATE (dynamic Huffman) inlined from opt.mjs: fixed 27 Nov
// (DP used to emit zero-bit matches for length/distance symbols the
// frequency pass never saw; dpParse now skips those and falls back to
// fixed Huffman, and the dynamic header is planned + validated first).
// Used as one more candidate on the winning filtered stream; kept only
// when it beats zlib level 9. Match-length loop compares 4 bytes at a
// time (identical matches, ~2x faster).

// Zopfli-lite optimal-parse DEFLATE (test module; to be inlined into main.ts).
// Node stdlib only. Deterministic: fixed block size, fixed chain cap.

// ---- DEFLATE length / distance tables
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

const LEN_SYM = new Uint16Array(259);
const LEN_EXT = new Uint8Array(259);
const LEN_EXTBITS = new Uint8Array(259);
for (let c = 0; c < 29; c++) {
  const base = LEN_BASE[c];
  const top = c === 28 ? 258 : LEN_BASE[c + 1] - 1;
  for (let l = base; l <= top; l++) { LEN_SYM[l] = 257 + c; LEN_EXT[l] = l - base; LEN_EXTBITS[l] = LEN_EXTRA[c]; }
}
const DIST_SYM = new Uint16Array(32769);
const DIST_EXT = new Uint16Array(32769);
const DIST_EXTBITS = new Uint8Array(32769);
for (let c = 0; c < 30; c++) {
  const base = DIST_BASE[c];
  const top = c === 29 ? 32768 : DIST_BASE[c + 1] - 1;
  for (let d = base; d <= top; d++) { DIST_SYM[d] = c; DIST_EXT[d] = d - base; DIST_EXTBITS[d] = DIST_EXTRA[c]; }
}

function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---- Huffman lengths: heap Huffman, then zlib-style overflow fix for maxLen.
function heapLengths(freq, maxLen) {
  const n = freq.length;
  const lens = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return lens;
  if (syms.length === 1) { lens[syms[0]] = 1; return lens; }
  // Simple O(m^2) Huffman tree (m <= 288, fine).
  // nodes: {freq, syms:[...]} merged; track depth per symbol via parent counts.
  let nodes = syms.map((s) => ({ f: freq[s], leaves: [s] }));
  const depth = new Map(syms.map((s) => [s, 0]));
  while (nodes.length > 1) {
    nodes.sort((a, b) => a.f - b.f);
    const a = nodes.shift(), b = nodes.shift();
    for (const s of a.leaves) depth.set(s, depth.get(s) + 1);
    for (const s of b.leaves) depth.set(s, depth.get(s) + 1);
    nodes.push({ f: a.f + b.f, leaves: a.leaves.concat(b.leaves) });
  }
  for (const s of syms) lens[s] = depth.get(s);
  // Length limiting, zlib gen_bitlen overflow handling.
  let max = 0;
  for (const s of syms) if (lens[s] > max) max = lens[s];
  if (max <= maxLen) return lens;
  const blCount = new Uint32Array(maxLen + 1);
  let overflow = 0;
  for (const s of syms) {
    if (lens[s] > maxLen) { overflow++; lens[s] = maxLen; }
    blCount[lens[s]]++;
  }
  // blCount[maxLen] includes the clamped ones; zlib's loop:
  while (overflow > 0) {
    let bits = maxLen - 1;
    while (bits > 0 && blCount[bits] === 0) bits--;
    blCount[bits]--;
    blCount[bits + 1] += 2;
    blCount[maxLen]--;
    overflow -= 2;
  }
  // Reassign lengths by frequency: most frequent -> shortest length.
  const sorted = [...syms].sort((a, b) => freq[b] - freq[a] || a - b);
  let k = 0;
  for (let len = 1; len <= maxLen; len++) {
    for (let j = 0; j < blCount[len]; j++) lens[sorted[k++]] = len;
  }
  return lens;
}

function checkLengths(lens, maxLen) {
  let kraft = 0;
  for (let i = 0; i < lens.length; i++) {
    if (lens[i] > maxLen) return false;
    if (lens[i] > 0) kraft += 1 / (1 << lens[i]);
  }
  return Math.abs(kraft - 1) < 1e-9;
}

// Canonical codes from lengths: returns {codes: Uint32Array, lens}.
function canonicalCodes(lens) {
  const n = lens.length;
  const codes = new Uint32Array(n);
  const blCount = new Uint32Array(16);
  for (let i = 0; i < n; i++) if (lens[i] > 0) blCount[lens[i]]++;
  const next = new Uint32Array(16);
  let code = 0;
  for (let bits = 1; bits <= 15; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    next[bits] = code;
  }
  for (let i = 0; i < n; i++) {
    const len = lens[i];
    if (len > 0) { codes[i] = next[len]; next[len]++; }
  }
  return codes;
}

// Reverse bits (DEFLATE writes Huffman codes MSB-first within the code).
function revBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) { r = (r << 1) | (code & 1); code >>>= 1; }
  return r;
}

class BitWriter {
  constructor(cap) { this.buf = new Uint8Array(cap); this.pos = 0; this.bitbuf = 0; this.bitcnt = 0; }
  bits(value, len) {
    this.bitbuf |= (value & ((1 << len) - 1)) << this.bitcnt;
    this.bitcnt += len;
    while (this.bitcnt >= 8) {
      this.buf[this.pos++] = this.bitbuf & 0xff;
      this.bitbuf >>>= 8;
      this.bitcnt -= 8;
    }
  }
  align() {
    if (this.bitcnt > 0) { this.buf[this.pos++] = this.bitbuf & 0xff; this.bitbuf = 0; this.bitcnt = 0; }
  }
  bytes() { return this.buf.subarray(0, this.pos); }
}

// ---- match finding over the whole stream (hash chains, 3-byte hash)
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const MAX_CHAIN = 48;

function hash3(d, i) {
  return (((d[i] << 16) ^ (d[i + 1] << 8) ^ d[i + 2]) * 2654435761) >>> (32 - HASH_BITS);
}

// For every position: longest match (len,dist) and a short-distance alternative.
function findMatches(data) {
  const n = data.length;
  const mLen = new Uint16Array(n);
  const mDist = new Uint16Array(n);
  const mLen2 = new Uint16Array(n);
  const mDist2 = new Uint16Array(n);
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const dv = new DataView(data.buffer, data.byteOffset, data.byteLength);
  for (let i = 0; i < n; i++) {
    if (i + 3 > n) break;
    const h = hash3(data, i);
    let cand = head[h];
    prev[i] = cand;
    head[h] = i;
    const maxLen = Math.min(258, n - i);
    let bestLen = 0, bestDist = 0;
    let altLen = 0, altDist = 0;
    let steps = 0;
    while (cand >= 0 && steps < MAX_CHAIN) {
      const dist = i - cand;
      if (dist > 32768) break;
      steps++;
      // match length: 4 bytes at a time, then the tail byte by byte
      let len = 0;
      while (len + 4 <= maxLen && dv.getUint32(cand + len, true) === dv.getUint32(i + len, true)) len += 4;
      while (len < maxLen && data[cand + len] === data[i + len]) len++;
      if (len >= 3) {
        if (len > bestLen || (len === bestLen && dist < bestDist)) { bestLen = len; bestDist = dist; }
        if (len >= bestLen - 2 && (altDist === 0 || dist < altDist)) { altLen = len; altDist = dist; }
        if (len >= 258) break;
      }
      cand = prev[cand];
    }
    mLen[i] = bestLen; mDist[i] = bestDist;
    mLen2[i] = altLen; mDist2[i] = altDist;
  }
  return { mLen, mDist, mLen2, mDist2 };
}

// Greedy parse using recorded matches -> frequencies.
function greedyFreqs(data, start, end, m) {
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  let i = start;
  while (i < end) {
    const len = m.mLen[i];
    if (len >= 3 && i + len <= end) {
      litFreq[LEN_SYM[len]]++;
      distFreq[DIST_SYM[m.mDist[i]]]++;
      i += len;
    } else {
      litFreq[data[i]]++;
      i++;
    }
  }
  litFreq[256]++;
  return { litFreq, distFreq };
}

// Optimal parse (DP) for one block, given Huffman lengths. Returns symbol ops:
// ops: array of {lit} or {len, dist}.
function dpParse(data, start, end, m, litLens, distLens) {
  const n = end - start;
  const INF = Infinity;
  const cost = new Float64Array(n + 1).fill(INF);
  const prevPos = new Int32Array(n + 1);
  const prevLen = new Int16Array(n + 1);
  const prevDist = new Int32Array(n + 1);
  cost[0] = 0;
  for (let i = 0; i < n; i++) {
    const c = cost[i];
    if (c === INF) continue;
    const pos = start + i;
    // literal (only if this byte's symbol has a code length: a symbol the
    // frequency pass never saw has length 0 and cannot be emitted at all)
    const litLen = litLens[data[pos]];
    if (litLen > 0) {
      const lc = c + litLen;
      if (lc < cost[i + 1]) { cost[i + 1] = lc; prevPos[i + 1] = i; prevLen[i + 1] = 1; prevDist[i + 1] = 0; }
    }
    // matches (longest, and short-distance alternative)
    for (let k = 0; k < 2; k++) {
      const len = k === 0 ? m.mLen[pos] : m.mLen2[pos];
      const dist = k === 0 ? m.mDist[pos] : m.mDist2[pos];
      if (len < 3 || dist === 0) continue;
      const useLen = Math.min(len, n - i);
      if (useLen < 3) continue;
      const sym = LEN_SYM[useLen];
      const dsym = DIST_SYM[dist];
      // BUGFIX (27 Nov): a length or distance symbol the frequency pass
      // never saw has length 0, so the DP used to treat such a match as
      // FREE and emitDynamic wrote zero bits for it, corrupting the stream
      // ("invalid distance too far back" on inflate). Skip such matches.
      if (litLens[sym] === 0 || distLens[dsym] === 0) continue;
      const mc = c + litLens[sym] + LEN_EXTBITS[useLen] + distLens[dsym] + DIST_EXTBITS[dist];
      if (mc < cost[i + useLen]) { cost[i + useLen] = mc; prevPos[i + useLen] = i; prevLen[i + useLen] = useLen; prevDist[i + useLen] = dist; }
    }
  }
  // No valid parse (some position unreachable without a zero-length symbol):
  // caller falls back to fixed Huffman for this block.
  if (!isFinite(cost[n])) return null;
  // Backtrack.
  const ops = [];
  let i = n;
  while (i > 0) {
    const p = prevPos[i];
    const len = prevLen[i];
    if (len === 1) ops.push({ lit: data[start + p] });
    else ops.push({ len, dist: prevDist[i] });
    i = p;
  }
  ops.reverse();
  return ops;
}

function freqsOfOps(ops) {
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  for (const op of ops) {
    if (op.lit !== undefined) litFreq[op.lit]++;
    else { litFreq[LEN_SYM[op.len]]++; distFreq[DIST_SYM[op.dist]]++; }
  }
  litFreq[256]++;
  return { litFreq, distFreq };
}

// Plan a dynamic-Huffman block header (no bits written). Returns the plan or
// null when the code-length code is not emittable (a used CL symbol got
// length 0, or the CL Kraft sum is not 1): caller then falls back to fixed.
function planDynamic(litLens, distLens) {
  let litCount = 288;
  while (litCount > 257 && litLens[litCount - 1] === 0) litCount--;
  let distCount = 30;
  while (distCount > 1 && distLens[distCount - 1] === 0) distCount--;
  const seq = [];
  for (let i = 0; i < litCount; i++) seq.push(litLens[i]);
  for (let i = 0; i < distCount; i++) seq.push(distLens[i]);
  const clFreq = new Uint32Array(19);
  const tokens = []; // {sym, extra, extraBits}
  {
    let i = 0;
    while (i < seq.length) {
      const v = seq[i];
      let run = 1;
      while (i + run < seq.length && seq[i + run] === v) run++;
      if (v === 0) {
        let r = run;
        while (r >= 11) { const take = Math.min(r, 138); tokens.push({ sym: 18, extra: take - 11, extraBits: 7 }); clFreq[18]++; r -= take; }
        if (r >= 3) { tokens.push({ sym: 17, extra: r - 3, extraBits: 3 }); clFreq[17]++; r = 0; }
        while (r > 0) { tokens.push({ sym: 0, extra: 0, extraBits: 0 }); clFreq[0]++; r--; }
      } else {
        tokens.push({ sym: v, extra: 0, extraBits: 0 }); clFreq[v]++;
        let r = run - 1;
        while (r >= 3) { const take = Math.min(r, 6); tokens.push({ sym: 16, extra: take - 3, extraBits: 2 }); clFreq[16]++; r -= take; }
        while (r > 0) { tokens.push({ sym: v, extra: 0, extraBits: 0 }); clFreq[v]++; r--; }
      }
      i += run;
    }
  }
  const clLens = heapLengths(clFreq, 7);
  for (const t of tokens) if (clLens[t.sym] === 0) return null;
  let kraft = 0;
  for (let s = 0; s < 19; s++) if (clFreq[s] > 0) kraft += 1 / (1 << clLens[s]);
  if (Math.abs(kraft - 1) > 1e-9) return null;
  const ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
  let hclen = 19;
  while (hclen > 4 && clLens[ORDER[hclen - 1]] === 0) hclen--;
  return { litCount, distCount, hclen, clLens, tokens, ORDER };
}

// Emit one dynamic-Huffman block (plan from planDynamic; BTYPE written here,
// BFINAL is written by the caller before this call).
function emitDynamic(w, ops, litLens, distLens, plan) {
  const litCodes = canonicalCodes(litLens);
  const distCodes = canonicalCodes(distLens);
  const clCodes = canonicalCodes(plan.clLens);
  w.bits(2, 2); // BTYPE dynamic (10) -- bits written LSB-first: value 2, 2 bits
  w.bits(plan.litCount - 257, 5);
  w.bits(plan.distCount - 1, 5);
  w.bits(plan.hclen - 4, 4);
  for (let i = 0; i < plan.hclen; i++) w.bits(plan.clLens[plan.ORDER[i]], 3);
  for (const t of plan.tokens) {
    w.bits(revBits(clCodes[t.sym], plan.clLens[t.sym]), plan.clLens[t.sym]);
    if (t.extraBits > 0) w.bits(t.extra, t.extraBits);
  }
  for (const op of ops) {
    if (op.lit !== undefined) {
      w.bits(revBits(litCodes[op.lit], litLens[op.lit]), litLens[op.lit]);
    } else {
      const sym = LEN_SYM[op.len];
      w.bits(revBits(litCodes[sym], litLens[sym]), litLens[sym]);
      if (LEN_EXTBITS[op.len] > 0) w.bits(LEN_EXT[op.len], LEN_EXTBITS[op.len]);
      const dsym = DIST_SYM[op.dist];
      w.bits(revBits(distCodes[dsym], distLens[dsym]), distLens[dsym]);
      if (DIST_EXTBITS[op.dist] > 0) w.bits(DIST_EXT[op.dist], DIST_EXTBITS[op.dist]);
    }
  }
  w.bits(revBits(litCodes[256], litLens[256]), litLens[256]);
}

// Fixed Huffman tables.
const FIXED_LIT_LENS = new Uint8Array(288);
for (let i = 0; i < 288; i++) FIXED_LIT_LENS[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
const FIXED_DIST_LENS = new Uint8Array(30).fill(5);

function emitFixed(w, ops) {
  const litCodes = canonicalCodes(FIXED_LIT_LENS);
  const distCodes = canonicalCodes(FIXED_DIST_LENS);
  w.bits(1, 2); // BTYPE fixed (01)
  for (const op of ops) {
    if (op.lit !== undefined) {
      w.bits(revBits(litCodes[op.lit], FIXED_LIT_LENS[op.lit]), FIXED_LIT_LENS[op.lit]);
    } else {
      const sym = LEN_SYM[op.len];
      w.bits(revBits(litCodes[sym], FIXED_LIT_LENS[sym]), FIXED_LIT_LENS[sym]);
      if (LEN_EXTBITS[op.len] > 0) w.bits(LEN_EXT[op.len], LEN_EXTBITS[op.len]);
      const dsym = DIST_SYM[op.dist];
      w.bits(revBits(distCodes[dsym], 5), 5);
      if (DIST_EXTBITS[op.dist] > 0) w.bits(DIST_EXT[op.dist], DIST_EXTBITS[op.dist]);
    }
  }
  w.bits(revBits(litCodes[256], 7), 7);
}

const BLOCK = 131072;

function optDeflate(data, deadlineMs) {
  const m = findMatches(data);
  if (deadlineMs !== undefined && Date.now() > deadlineMs) return null;
  return optDeflateInner(data, m, deadlineMs);
}

function optDeflateInner(data, m, deadlineMs) {
  const n = data.length;
  const out = new Uint8Array(n + Math.floor(n / 8) + 65536);
  const w = new BitWriter(out.length);
  // zlib header 0x78 0x9C written as raw bytes: use bit writer at byte boundary.
  w.buf[w.pos++] = 0x78;
  w.buf[w.pos++] = 0x9c;
  const nBlocks = Math.max(1, Math.ceil(n / BLOCK));
  for (let b = 0; b < nBlocks; b++) {
    if (deadlineMs !== undefined && Date.now() > deadlineMs) return null;
    const start = b * BLOCK;
    const end = Math.min(n, start + BLOCK);
    const last = b === nBlocks - 1;
    const emitFixedBlock = () => {
      w.bits(last ? 1 : 0, 1);
      const fops = dpParse(data, start, end, m, FIXED_LIT_LENS, FIXED_DIST_LENS);
      emitFixed(w, fops);
    };
    // Iteration 1: greedy freqs -> lengths -> DP -> freqs -> lengths -> DP.
    let { litFreq, distFreq } = greedyFreqs(data, start, end, m);
    let litLens = heapLengths(litFreq, 15);
    let distLens = heapLengths(distFreq, 15);
    if (!checkLengths(litLens, 15) || !checkLengths(distLens, 15)) {
      emitFixedBlock();
      continue;
    }
    let ops = dpParse(data, start, end, m, litLens, distLens);
    if (ops === null) { emitFixedBlock(); continue; }
    ({ litFreq, distFreq } = freqsOfOps(ops));
    litLens = heapLengths(litFreq, 15);
    distLens = heapLengths(distFreq, 15);
    if (!checkLengths(litLens, 15) || !checkLengths(distLens, 15)) {
      emitFixedBlock();
      continue;
    }
    ops = dpParse(data, start, end, m, litLens, distLens);
    if (ops === null) { emitFixedBlock(); continue; }
    const plan = planDynamic(litLens, distLens);
    if (plan === null) { emitFixedBlock(); continue; }
    w.bits(last ? 1 : 0, 1);
    emitDynamic(w, ops, litLens, distLens, plan);
  }
  w.align();
  const adler = adler32(data);
  w.buf[w.pos++] = (adler >>> 24) & 0xff;
  w.buf[w.pos++] = (adler >>> 16) & 0xff;
  w.buf[w.pos++] = (adler >>> 8) & 0xff;
  w.buf[w.pos++] = adler & 0xff;
  return w.bytes();
}

// ---------------------------------------------------------------- main

for (const id of readdirSync(I).sort()) {
  const { width, height, rgba } = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), encodeOne(rgba, width, height));
}
