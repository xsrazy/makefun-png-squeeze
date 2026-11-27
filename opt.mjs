// Zopfli-lite optimal-parse DEFLATE (test module; to be inlined into main.ts).
// Node stdlib only. Deterministic: fixed block size, fixed chain cap.
import { deflateSync, inflateSync } from 'node:zlib';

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

export function adler32(bytes) {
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

export function checkLengths(lens, maxLen) {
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

export function optDeflate(data, deadlineMs) {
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

export { findMatches, dpParse, greedyFreqs, heapLengths, canonicalCodes, planDynamic, emitDynamic, emitFixed, BitWriter, FIXED_LIT_LENS, FIXED_DIST_LENS };

// ---- test harness (run directly)
if (process.argv[1] && process.argv[1].endsWith('opt.mjs')) {
  const { readFileSync } = await import('node:fs');
  const mode = process.argv[2];
  if (mode === 'random') {
    for (const [name, gen] of [
      ['zeros', () => new Uint8Array(200000)],
      ['text', () => { const d = new Uint8Array(200000); const s = 'hello world, this is a test of compression. '; for (let i = 0; i < d.length; i++) d[i] = s.charCodeAt(i % s.length); return d; }],
      ['rand', () => { const d = new Uint8Array(200000); for (let i = 0; i < d.length; i++) d[i] = (Math.random() * 256) | 0; return d; }],
      ['mixed', () => { const d = new Uint8Array(300000); for (let i = 0; i < d.length; i++) d[i] = i % 97 < 50 ? 0 : (Math.random() * 256) | 0; return d; }],
    ]) {
      const data = gen();
      const t0 = Date.now();
      const opt = optDeflate(data);
      const t1 = Date.now();
      const z = deflateSync(data, { level: 9, memLevel: 9 });
      const back = inflateSync(opt);
      const ok = back.length === data.length && back.every((v, i) => v === data[i]);
      console.log(name, 'opt', opt.length, 'zlib9', z.length, 'ratio', (opt.length / z.length).toFixed(3), 'roundtrip', ok, (t1 - t0) + 'ms');
    }
  } else if (mode === 'file') {
    const data = new Uint8Array(readFileSync(process.argv[3]));
    const t0 = Date.now();
    const opt = optDeflate(data);
    const t1 = Date.now();
    const z = deflateSync(data, { level: 9, memLevel: 9 });
    const back = inflateSync(opt);
    const ok = back.length === data.length && back.every((v, i) => v === data[i]);
    console.log('file', process.argv[3], 'len', data.length, 'opt', opt.length, 'zlib9', z.length, 'ratio', (opt.length / z.length).toFixed(3), 'roundtrip', ok, (t1 - t0) + 'ms');
  }
}
