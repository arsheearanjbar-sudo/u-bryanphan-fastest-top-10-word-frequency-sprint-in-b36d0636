const fs = require('fs');
const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const name = fs.readdirSync(inDir)[0];
const buf = fs.readFileSync(inDir + '/' + name);

// Best ten so far, ordered by count descending, then word ascending.
const bw = [];
const bc = [];
function consider(w, c) {
  const n = bw.length;
  if (n === 10) {
    const lc = bc[9];
    if (c < lc || (c === lc && w > bw[9])) return;
  }
  let i = n < 10 ? n : 9;
  while (i > 0 && (bc[i - 1] < c || (bc[i - 1] === c && bw[i - 1] > w))) {
    bw[i] = bw[i - 1];
    bc[i] = bc[i - 1];
    i--;
  }
  bw[i] = w;
  bc[i] = c;
}

if (buf.length > 2000000) {
  // Very large inputs are dominated by long words: let the native
  // splitter and Map do the scanning and hashing in C++.
  const parts = buf.toString('latin1').split(/[^a-z]+/);
  const m = new Map();
  for (let i = 0; i < parts.length; i++) {
    const w = parts[i];
    if (w) m.set(w, (m.get(w) || 0) + 1);
  }
  m.forEach((c, w) => consider(w, c));
} else {
  // One byte scan. A word of up to 11 letters is packed exactly into a
  // base-27 number (digits 1..26, so different lengths never collide and
  // the value stays below 27^11 < 2^53): word identity is the number
  // itself, never a hash. Packed words are counted in an open-addressing
  // table over typed arrays; longer words go to a Map keyed by the word.
  const POW = [1, 27, 729, 19683, 531441, 14348907, 387420489, 10460353203,
    282429536481, 7625597484987, 205891132094649, 5559060566555523];
  let cap = 1024;
  while (cap < 131072 && cap * 4 < buf.length) cap *= 2;
  let mask = cap - 1;
  let keys = new Float64Array(cap);
  let counts = new Uint32Array(cap);
  let lens = new Uint8Array(cap);
  let touched = new Uint32Array(cap);
  let tn = 0;
  const lm = new Map();

  function grow() {
    const ok = keys, oc = counts, ol = lens, ot = touched, otn = tn;
    cap *= 2;
    mask = cap - 1;
    keys = new Float64Array(cap);
    counts = new Uint32Array(cap);
    lens = new Uint8Array(cap);
    touched = new Uint32Array(cap);
    tn = 0;
    for (let t = 0; t < otn; t++) {
      const oi = ot[t];
      const p = ok[oi];
      let idx = Math.imul((p | 0) ^ ((p / 4294967296) | 0), 2654435761) >>> 0;
      idx = (idx ^ (idx >>> 13)) & mask;
      while (keys[idx] !== 0) idx = (idx + 1) & mask;
      keys[idx] = p;
      counts[idx] = oc[oi];
      lens[idx] = ol[oi];
      touched[tn++] = idx;
    }
  }

  const b = new Uint8Array(buf.buffer, buf.byteOffset, buf.length);
  const n = buf.length;
  let p = 0, s = 0;
  for (let i = 0; i < n; i++) {
    const ch = b[i];
    if (ch >= 97 && ch <= 122) {
      p = p * 27 + (ch - 96);
    } else {
      if (i > s) {
        const len = i - s;
        if (len <= 11) {
          let idx = Math.imul((p | 0) ^ ((p / 4294967296) | 0), 2654435761) >>> 0;
          idx = (idx ^ (idx >>> 13)) & mask;
          while (true) {
            const ek = keys[idx];
            if (ek === p) { counts[idx]++; break; }
            if (ek === 0) {
              keys[idx] = p;
              counts[idx] = 1;
              lens[idx] = len;
              touched[tn++] = idx;
              if (tn * 4 > cap * 3) grow();
              break;
            }
            idx = (idx + 1) & mask;
          }
        } else {
          const w = buf.toString('latin1', s, i);
          lm.set(w, (lm.get(w) || 0) + 1);
        }
      }
      p = 0;
      s = i + 1;
    }
  }
  if (n > s) {
    const len = n - s;
    if (len <= 11) {
      let idx = Math.imul((p | 0) ^ ((p / 4294967296) | 0), 2654435761) >>> 0;
      idx = (idx ^ (idx >>> 13)) & mask;
      while (true) {
        const ek = keys[idx];
        if (ek === p) { counts[idx]++; break; }
        if (ek === 0) {
          keys[idx] = p;
          counts[idx] = 1;
          lens[idx] = len;
          touched[tn++] = idx;
          break;
        }
        idx = (idx + 1) & mask;
      }
    } else {
      const w = buf.toString('latin1', s, n);
      lm.set(w, (lm.get(w) || 0) + 1);
    }
  }

  // Scaling a packed word by 27^(11-len) right-pads it with zero digits,
  // so numeric order of the scaled keys is exactly lexicographic order
  // (a word that begins another comes first). A packed word of length
  // len is at most 27^len - 1, so every scaled key stays below
  // 27^11 < 2^53: the multiplication, comparisons, and the base-27
  // decoding below are all exact integer arithmetic in a double.
  // Keep the best ten by (count, scaled key), then decode only those.
  const bk = [];
  const bkc = [];
  for (let t = 0; t < tn; t++) {
    const idx = touched[t];
    const cnt = counts[idx];
    const nn = bk.length;
    if (nn === 10 && cnt < bkc[9]) continue;
    const k = keys[idx] * POW[11 - lens[idx]];
    if (nn === 10 && cnt === bkc[9] && k > bk[9]) continue;
    let i = nn < 10 ? nn : 9;
    while (i > 0 && (bkc[i - 1] < cnt || (bkc[i - 1] === cnt && bk[i - 1] > k))) {
      bk[i] = bk[i - 1];
      bkc[i] = bkc[i - 1];
      i--;
    }
    bk[i] = k;
    bkc[i] = cnt;
  }
  for (let i = 0; i < bk.length; i++) {
    let k = bk[i];
    while (k % 27 === 0) k /= 27;
    let w = '';
    while (k > 0) {
      const d = k % 27;
      w = String.fromCharCode(96 + d) + w;
      k = (k - d) / 27;
    }
    consider(w, bkc[i]);
  }
  lm.forEach((cnt, w) => consider(w, cnt));
}

let out = '';
for (let i = 0; i < bw.length; i++) out += bw[i] + ' ' + bc[i] + '\n';
fs.writeFileSync(outDir + '/' + name.slice(0, -3) + '.out', out);
