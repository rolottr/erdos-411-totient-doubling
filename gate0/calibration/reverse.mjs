import {spawnSync} from "node:child_process";
import {fileURLToPath} from "node:url";

const composite = new Uint8Array(9000);
const primes = [];
for (let i = 3; i < composite.length; i += 2) {
  if (composite[i]) continue;
  primes.push(BigInt(i));
  for (let j = i*i; j < composite.length; j += 2*i) composite[j] = 1;
}
const edges = new Map(primes.slice(1,121).map(q =>
  [q, primes.slice(1,121).filter(t => t > q && (t-1n)%q === 0n)]));

function run(factors, minimum) {
  let m = 1n, t = 1n;
  const rank = new Map();
  for (const q of factors) {
    m *= q;
    t *= q-1n;
    let length = 1;
    for (const r of edges.get(q)) {
      if (rank.has(r)) length = Math.max(length, rank.get(r)+1);
    }
    rank.set(q, length);
  }
  if ((4n*m+1n)%3n !== 0n) return;
  const p = (4n*m+1n)/3n;
  const h = Math.max(minimum, ...rank.values());
  let x = 2n*p*m+(p-1n)*t, y = 2n*p*m;
  let prod = 1n, phi = 1n, i = 0;
  for (let j = 2; j <= h; ++j) {
    const limit = p**BigInt(j);
    while (prod * primes[i] < limit) {
      prod *= primes[i];
      phi *= primes[i++] - 1n;
    }
    x *= (2n*prod+phi)*p - phi;
    y *= 2n*p*prod;
  }
  if (x*(3n*p-1n) <= 4n*p*y) {
    console.log("VIOLATION: reverse M="+m);
    process.exit(10);
  }
  console.log([m, p, h, 1].join(" "));
}

if (process.argv.includes("--self-test")) {
  const child = spawnSync(process.execPath, ["--single-threaded", fileURLToPath(import.meta.url), "--plant"]);
  if (child.status !== 10 || child.stdout.toString().trim() !== "VIOLATION: reverse M=5") process.exit(1);
  process.stdout.write(child.stdout);
  run([5n], 2);
  console.log("CONTROL_OK");
} else if (process.argv.includes("--plant")) {
  run([5n], 1);
} else {
  for (let omitted = 0; omitted < 120; ++omitted) {
    const factors = [];
    for (let j = 1; j <= 120; ++j) {
      if (j === omitted) continue;
      factors.unshift(primes[j]);
      if (j > omitted) run(factors, 2);
    }
  }
}
