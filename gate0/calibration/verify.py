"""Finite calibration for the Lean arguments. No claims above the tested ranges."""
import hashlib
import json
import math
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

LIMIT = 20000
MAX_FACTORS = 6


def require(ok, detail):
    if not ok:
        print("VIOLATION:", detail)
        raise SystemExit(10)


def prime(x):
    return x >= 2 and all(x % d for d in range(2, math.isqrt(x) + 1))


def prefixes(k, a=3, b=2, factors=()):
    # a prod(q-1) = b prod(q) + 2. Bound the next factor by the union bound.
    d = a - b
    if d <= 0:
        return
    if k == 1:
        x, rem = divmod(a + 2, d)
        if not rem and (not factors or x > factors[-1]) and x >= 5 and prime(x):
            yield factors + (x,)
        return
    lower = max(factors[-1] + 1 if factors else 5, a // d + 1)
    for x in range(lower | 1, (k * a + 2) // d + 1, 2):
        if factors == (5,) and x == 7 and k == 6:
            # At length seven test the two branches with 35 not dividing M.
            continue
        if k == 2 and (a * (x - 1) + 2) % (d * x - a):
            continue
        if all((x - 1) % q for q in factors) and prime(x):
            yield from prefixes(k - 1, a * (x - 1), b * x, factors + (x,))


def verify_solutions(allowed):
    seen = []
    for k in range(1, MAX_FACTORS + 1):
        for factors in prefixes(k):
            m = math.prod(factors)
            t = math.prod(q - 1 for q in factors)
            p = 2 * t - 1
            require((3*k+2)*m <= (3*k+2)**(2**k), ("prefix growth", k, m))
            require(m in allowed, f"unexpected M={m}, primes={factors}")
            require(4 * m + 1 == 3 * p and 3 * t == 2 * (m + 1), factors)
            extra = sum(q % 4 == 1 for q in factors)
            require((m + 1) % (2 ** (k + extra - 1)) == 0, m)
            require((p + 1) % (2 ** (k + extra + 1)) == 0, p)
            require(prime(p) == (m in (5, 35)), p)
            seen.append(m)
    require(seen == allowed, seen)
    require(next(prefixes(7), None) is None, "seven-factor branch outside 35")
    return seen


def valuations(n):
    factors = {}
    q = 2
    while q*q <= n:
        while n % q == 0:
            factors[q] = factors.get(q, 0) + 1
            n //= q
        q += 1
    if n > 1:
        factors[n] = 1
    return factors


def chains(n):
    height = {}
    for q, v in sorted(valuations(n).items(), reverse=True):
        height[q] = v + max([h for r, h in height.items() if (r-1) % q == 0] + [0])
    return height


def check_transition(x, t):
    y = x + t // 2
    after = chains(y)
    for q, h in chains(x).items():
        require(after.get(q, 0) >= h-1, (x, y, q, h))
    if (x % 3 == 0) != (y % 3 == 0):
        require(t % 3 and x % 9 and all(q % 3 != 1 for q in valuations(x)), (x, y))


def check_ratio(n, phi, factors):
    # Lower sums for the logarithms. A uniform lower estimate suffices for calibration.
    mass = math.prod(Fraction(q+1, q) for q in factors)
    require(Fraction(n, phi) <= mass, ("mass", n))
    for y in (1, 2, 8, 32, 128):
        bound = 2 + 4*(sum(Fraction(1,i) for i in range(2,y+1))
                       + Fraction((2*n).bit_length()-1, 2*y))
        require(mass <= bound, ("harmonic", n, y))


def check_steps(limit):
    phi = list(range(limit + 1))
    primes = []
    for q in range(2, limit + 1):
        if phi[q] == q:
            primes.append(q)
            for x in range(q, limit + 1, q):
                phi[x] -= phi[x] // q
    require(prime(607) and 607 % 8 == 7 and 4*455+1 == 3*607 and 455 % 3 and
            455 % 11 and 3*phi[455] < 2*455, "missing eleven")
    for n in range(1, 14):
        d = 5 * math.prod(6*i+1 for i in range(n))
        t = math.prod(q**(a-1)*(q-1) for q, a in valuations(d).items())
        h = sum(Fraction(1,i+1) for i in range(n))
        require(d % 6 == 5 and h*t <= 6*d, ("progression mass", n))
        for steps in (1, 2, 4, 10):
            b = d**(2*steps+1)
            a = (4*b+1)//3
            require(3*a == 4*b+1 and a % 8 == 7 and math.gcd(a,8*b) == 1,
                    ("Dirichlet residue", n, steps))
    for d in range(5, 200, 30):
        for k in range(4):
            for c in (1, 3, 5, 7, 11, 21, 65):
                x = c*d**(k+1)
                t = math.prod(q**(v-1)*(q-1) for q, v in valuations(x).items())
                require(t % 4 == 0 and (t//2) % (d**k) == 0 and d*t <= x*phi[d],
                        ("power retention", d, k, c))
    count = 0
    for x in range(1, limit+1, 100):
        check_ratio(x, phi[x], valuations(2*x))
    primorial, t = 1, 1
    for p in primes[1:120]:
        primorial *= p
        t *= p-1
        check_ratio(primorial, t, primes[:primes.index(p)+1])
    for x in range(3, limit+1, 2):
        require(phi[x]**2 >= x, ("odd square bound", x))
        check_transition(x, phi[x])
    for k in (3, 10, 30, 70):
        x = 3**k * 7**3 * 43 * 173
        check_transition(x, 2 * 3**(k-1) * 6 * 7**2 * 42 * 172)
    hits = []
    for p in primes:
        if p % 8 != 7:
            continue
        power, e = p, 1
        while power <= limit:
            count += 1
            u = (2 * power + phi[power]) // 4
            require(u % 2 and u % 3 and 4 * u == power // p * (3 * p - 1), power)
            i, total, ratio = 0, 0, Fraction(1)
            while u < power and phi[u] % 4 == 0:
                require(u % (p ** max(0, e - 1 - i)) == 0, (p, e, i))
                require(u % p or phi[u] % (p - 1) == 0, (p, e, u))
                ratio *= 1 + Fraction(phi[u], 2 * u)
                total += phi[u]
                u += phi[u] // 2
                i += 1
                if i == 1 and u <= limit:
                    require(3*phi[u] > 2*(power//p), ("second step", p, e, u))
            if u == power:
                require(e <= i and 2 * total == power // p * (p + 1), (p, e))
                require(ratio == Fraction(4 * p, 3 * p - 1), ratio)
                hits.append((power, i + 1))
            power *= p
            e += 1
    require(hits == [(7, 2), (47, 2)], hits)
    return count, hits


def reverse_test(width, min_steps=2, emit=False):
    from bisect import bisect_left
    odds = [q for q in range(3, 12000, 2) if prime(q)]
    prods = [1]
    phis = [1]
    for q in odds:
        prods.append(prods[-1]*q)
        phis.append(phis[-1]*(q-1))
    pool = odds[1:width+1]
    links = [[i for i in range(j) if (q-1) % pool[i] == 0] for j,q in enumerate(pool)]
    tested = 0
    top = 0
    m,phi = 1,1
    for j,q in enumerate(pool):
        m *= q
        phi *= q-1
        for omit in range(-1,j):
            M = m if omit == -1 else m // pool[omit]
            if M % 3 != 2:
                continue
            t = phi if omit == -1 else phi // (pool[omit]-1)
            p = (4*M+1)//3
            top = max(p,top)
            tested += 1
            lengths = []
            for i in range(j+1):
                lengths.append(0 if i == omit else 1 + max((lengths[h] for h in links[i]), default=0))
            height = max(min_steps,max(lengths))
            lhs = (2*p*M+(p-1)*t) * (3*p-1)
            rhs = 2*p*M * (4*p)
            power = p
            for i in range(1,height):
                power *= p
                a = bisect_left(prods,power)
                require(a < len(prods), "short sieve")
                d = 2*p*prods[a-1]
                lhs *= d + (p-1)*phis[a-1]
                rhs *= d
            if emit:
                print(M, p, height, int(lhs > rhs))
            require(lhs > rhs, f"reverse M={M} p={p} steps={height}")
    return tested, len(str(top))


def self_test():
    for mode, code, token in [("--plant", 10, "VIOLATION: unexpected M=35"),
                              ("--control", 0, "CONTROL_OK"),
                              ("--plant-reverse", 10, "VIOLATION: reverse M=5"),
                              ("--control-reverse", 0, "CONTROL_OK")]:
        result = subprocess.run([sys.executable, __file__, mode], capture_output=True, text=True)
        require(result.returncode == code and token in result.stdout, (mode, result.stderr))
        print(result.stdout.strip())


def main():
    allowed = [5, 35, 1295, 1679615]
    if "--self-test" in sys.argv:
        self_test()
        return
    if "--witnesses" in sys.argv:
        reverse_test(120, emit=True)
        return
    if "--plant-reverse" in sys.argv or "--control-reverse" in sys.argv:
        reverse_test(1, 1 if "--plant-reverse" in sys.argv else 2)
        print("CONTROL_OK")
        return
    if "--plant" in sys.argv:
        allowed.remove(35)
    seen = verify_solutions(allowed)
    if "--control" in sys.argv:
        print("CONTROL_OK")
        return
    count, hits = check_steps(LIMIT)
    values = {"limit": str(LIMIT), "max_factors": str(MAX_FACTORS), "powers": str(count)}
    width = 120
    tested, digits = reverse_test(width)
    values.update(width=str(width), tested=str(tested), digits=str(digits))
    script = Path(__file__)
    manifest = {"script": script.name, "script_sha256": hashlib.sha256(script.read_bytes()).hexdigest(),
                "constants": values}
    path = script.with_name("constants.json")
    data = json.dumps(manifest, indent=2, sort_keys=True) + "\n"
    if not path.exists() or path.read_text() != data:
        path.write_text(data)
    print(json.dumps({"solutions": seen, "cycles": hits, "constants": values}, sort_keys=True))
    for p, _ in hits:
        ratio = Fraction(4 * p, 3 * p - 1)
        print(f"p={p} ratio={ratio} ~ {float(ratio):.9f}, excess over 4/3 ~ {float(ratio-Fraction(4,3)):.9f}")


if __name__ == "__main__":
    main()
