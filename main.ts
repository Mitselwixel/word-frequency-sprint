// Fastest Top-10 Word Frequency Sprint in Node.
//
// Strategy: one pass over the raw bytes, no per-word strings.
// Each word's first 12 bytes are folded into a single number,
// key = key * 27 + byte. Letter bytes are 97..122, a range narrower
// than the base 27, so for words up to 10 letters this packing is
// exact in a double (< 2^53) and unique across lengths too: the
// smallest (L+1)-letter key exceeds the largest L-letter key.
// Longer words share the key space as a hash and are verified
// byte-for-byte against their first occurrence, so collisions
// between distinct long words only cost extra probes, never counts.
//
// Counts live in an open-addressing hash table over typed arrays
// (Float64 keys, Int32 counts/offsets), grown at 60% load.
// The top 10 is picked by a threshold pass over the distinct slots:
// everything above the 10th-largest count, plus the
// lexicographically smallest words tied at that count.

import { readdirSync, readFileSync, writeFileSync } from 'node:fs';

// The grader mounts /input and /output; the kit's local process
// driver passes its scratch directories through the environment.
const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const name = readdirSync(inDir)[0];
const buf = readFileSync(inDir + '/' + name);
const n = buf.length;

// Table sized from the input length; grows if the vocabulary is
// larger than the estimate.
let size = 4096;
while (size < n / 24 && size < 262144) size <<= 1;
let mask = size - 1;
let shift = 32 - Math.log2(size);
let keys = new Float64Array(size);
let counts = new Int32Array(size);
let offs = new Int32Array(size);
let slots = new Int32Array(size);
let nDistinct = 0;

let i = 0;
while (i < n) {
  // Skip whitespace (space, tab, LF, CR are all <= 32; letters > 32).
  // Reading past the end yields undefined, which fails both tests,
  // so the inner loops need no explicit bounds check.
  let c = buf[i];
  while (c <= 32) { i++; c = buf[i]; }
  if (i >= n) break;

  const start = i;
  // First 12 letters unrolled; any remainder is skipped over.
  let key = c; i++; c = buf[i];
  if (c > 32) { key = key * 27 + c; i++; c = buf[i];
  if (c > 32) { key = key * 27 + c; i++; c = buf[i];
  if (c > 32) { key = key * 27 + c; i++; c = buf[i];
  if (c > 32) { key = key * 27 + c; i++; c = buf[i];
  if (c > 32) { key = key * 27 + c; i++; c = buf[i];
  if (c > 32) { key = key * 27 + c; i++; c = buf[i];
  if (c > 32) { key = key * 27 + c; i++; c = buf[i];
  if (c > 32) { key = key * 27 + c; i++; c = buf[i];
  if (c > 32) { key = key * 27 + c; i++; c = buf[i];
  if (c > 32) { key = key * 27 + c; i++; c = buf[i];
  if (c > 32) { key = key * 27 + c; i++; c = buf[i];
  while (c > 32) { i++; c = buf[i]; }
  } } } } } } } } } } }
  const len = i - start;

  let slot = Math.imul(key | 0, 2654435761) >>> shift;
  for (;;) {
    const ek = keys[slot];
    if (ek === 0) {
      keys[slot] = key;
      counts[slot] = 1;
      offs[slot] = start;
      slots[nDistinct++] = slot;
      if (nDistinct > size * 0.6) {
        const ok = keys, oc = counts, oo = offs, os = slots;
        size <<= 1;
        mask = size - 1;
        shift = 32 - Math.log2(size);
        keys = new Float64Array(size);
        counts = new Int32Array(size);
        offs = new Int32Array(size);
        slots = new Int32Array(size);
        let nd = 0;
        for (let j = 0; j < nDistinct; j++) {
          const s = os[j];
          const kk = ok[s];
          let hh = Math.imul(kk | 0, 2654435761) >>> shift;
          while (keys[hh] !== 0) hh = (hh + 1) & mask;
          keys[hh] = kk;
          counts[hh] = oc[s];
          offs[hh] = oo[s];
          slots[nd++] = hh;
        }
      }
      break;
    }
    if (ek === key) {
      if (len > 10) {
        // Key may not be unique past 10 letters: verify the bytes
        // and that the stored word ends where this one does.
        const o = offs[slot];
        let eq = true;
        for (let j = 0; j < len; j++) {
          if (buf[o + j] !== buf[start + j]) { eq = false; break; }
        }
        if (eq && buf[o + len] > 32) eq = false;
        if (!eq) { slot = (slot + 1) & mask; continue; }
      }
      counts[slot]++;
      break;
    }
    slot = (slot + 1) & mask;
  }
}

function wordAt(s) {
  const o = offs[s];
  let e = o;
  while (buf[e] > 32) e++;
  return buf.toString('latin1', o, e);
}

let out = '';
if (nDistinct > 0) {
  let chosen;
  if (nDistinct <= 10) {
    chosen = [];
    for (let j = 0; j < nDistinct; j++) chosen.push(slots[j]);
  } else {
    // 10th-largest count as the threshold.
    const top = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let filled = 0;
    for (let j = 0; j < nDistinct; j++) {
      const c = counts[slots[j]];
      if (filled < 10) {
        top[filled++] = c;
        if (filled === 10) top.sort((a, b) => b - a);
      } else if (c > top[9]) {
        let p = 9;
        while (p > 0 && top[p - 1] < c) { top[p] = top[p - 1]; p--; }
        top[p] = c;
      }
    }
    const threshold = top[9];
    const greater = [];
    const ties = [];
    for (let j = 0; j < nDistinct; j++) {
      const s = slots[j];
      const c = counts[s];
      if (c > threshold) greater.push(s);
      else if (c === threshold) ties.push([wordAt(s), s]);
    }
    ties.sort((a, b) => (a[0] < b[0] ? -1 : 1));
    // Carry the already-decoded tie words through, so no word is
    // decoded twice.
    chosen = greater
      .map((s) => [wordAt(s), counts[s]])
      .concat(ties.slice(0, 10 - greater.length).map((t) => [t[0], counts[t[1]]]));
  }
  const rows = nDistinct <= 10
    ? chosen.map((s) => [wordAt(s), counts[s]])
    : chosen;
  rows.sort((a, b) => b[1] - a[1] || (a[0] < b[0] ? -1 : 1));
  out = rows.map(([w, c]) => w + ' ' + c).join('\n') + '\n';
}

const outName = name.endsWith('.in') ? name.slice(0, -3) + '.out' : name + '.out';
writeFileSync(outDir + '/' + outName, out);
