#!/usr/bin/env python3
"""
Check-first verification script for Erdős Problem #411 claims.
Uses exact integer and Fraction arithmetic only, explicit SystemExit failures
(never assert), and includes a --self-test planted-failure mode.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import math
import sys


def fail(msg: str) -> None:
    raise SystemExit(f"CHECK FAILED: {msg}")


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factorize(n: int) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    d = 2
    t = n
    while d * d <= t:
        if t % d == 0:
            e = 0
            while t % d == 0:
                t //= d
                e += 1
            out.append((d, e))
        d = 3 if d == 2 else d + 2
    if t > 1:
        out.append((t, 1))
    return out


def totient(n: int) -> int:
    if n == 0:
        return 0
    res = n
    for p, _ in factorize(n):
        res = (res // p) * (p - 1)
    return res


def g(n: int) -> int:
    return n + totient(n)


def v2(n: int) -> int:
    if n <= 0:
        fail(f"v2 called on non-positive {n}")
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def odd_part(n: int) -> int:
    if n <= 0:
        fail(f"odd_part called on non-positive {n}")
    while n % 2 == 0:
        n //= 2
    return n


def step_val(u: int) -> int:
    return v2(2 * u + totient(u))


def T(u: int) -> int:
    return odd_part(2 * u + totient(u))


def check_claim1_parity_and_small(limit: int = 2000, planted_bug: bool = False) -> str:
    # Claim 1:
    # - For odd n >= 3: g^[k](n) is odd and >= 3 for all k >= 0.
    # - For n = 2: g^[k](2) is odd for all k >= 1.
    # - For n = 1: g^[k](1) is odd for all k >= 2.
    # - For even n >= 4: g^[k](n) is even and >= 4 for all k >= 0.
    for n in range(1, limit + 1):
        x = n
        for k in range(12):
            if n == 1:
                if k >= 2 and x % 2 == 0:
                    fail(f"Claim 1: g^[{k}](1) = {x} is even")
            elif n == 2:
                if k >= 1 and x % 2 == 0:
                    fail(f"Claim 1: g^[{k}](2) = {x} is even")
            elif n % 2 == 1:
                # Planted bug: falsely claim odd seeds become even after 1 step
                if planted_bug and k == 1:
                    if x % 2 == 1:
                        fail(f"Planted failure triggered: g({n}) = {x} is odd, not even")
                if x % 2 == 0 or x < 3:
                    fail(f"Claim 1: odd seed {n} gave g^[{k}] = {x}")
            else:
                if x % 2 == 1 or x < 4:
                    fail(f"Claim 1: even seed {n} >= 4 gave g^[{k}] = {x}")
            x = g(x)
    return f"Claim 1 (parity & small seeds, 1 <= n <= {limit}, 12 steps): HOLDS"


def check_claim2_r1_impossibility(limit: int = 3000) -> str:
    # Claim 2: For all m >= 2, g(m) < 2*m, and for all n >= 1, k >= 1, g^[k](n) >= 2.
    for m in range(2, limit + 1):
        if not (g(m) < 2 * m):
            fail(f"Claim 2: g({m}) = {g(m)} not < {2 * m}")
    for n in range(1, limit + 1):
        if g(n) < 2:
            fail(f"Claim 2: g({n}) = {g(n)} < 2")
    return f"Claim 2 (r=1 impossibility, m <= {limit}): HOLDS"


def check_claim3_odd_part_and_stepval(u_limit: int = 2000) -> str:
    # Claim 3:
    # - For 1 <= a <= 6 and odd 1 <= u <= u_limit:
    #   g(2^a * u) == 2^(a - 1 + step_val(u)) * T(u)
    # - step_val(1) == 0, T(1) == 3, step_val(3) == 3, T(3) == 1
    # - For odd u >= 3:
    #   step_val(u) >= 1
    #   step_val(u) == 1 iff 4 | phi(u) iff T(u) == u + phi(u)//2
    #   step_val(u) >= 2 iff u = p^e with p % 4 == 3
    #   step_val(u) == 2 iff u = p^e with p % 8 == 7
    #   step_val(u) >= 3 iff u = p^e with p % 8 == 3
    if step_val(1) != 0 or T(1) != 3 or step_val(3) != 3 or T(3) != 1:
        fail("Claim 3: base values at u=1,3 failed")
    for u in range(1, u_limit + 1, 2):
        sv = step_val(u)
        tu = T(u)
        if tu % 2 == 0 or tu < 1:
            fail(f"Claim 3: T({u}) = {tu} not odd positive")
        for a in range(1, 7):
            lhs = g((1 << a) * u)
            rhs = (1 << (a - 1 + sv)) * tu
            if lhs != rhs:
                fail(f"Claim 3: g(2^{a}*{u}) = {lhs} != {rhs}")
        if u >= 3:
            ph = totient(u)
            if sv < 1:
                fail(f"Claim 3: step_val({u}) = {sv} < 1")
            div4 = (ph % 4 == 0)
            if (sv == 1) != div4:
                fail(f"Claim 3: step_val({u})={sv} vs 4|phi({u})={div4}")
            if sv == 1 and tu != u + ph // 2:
                fail(f"Claim 3: T({u})={tu} != u+phi/2")
            fac = factorize(u)
            is_pp_3mod4 = (len(fac) == 1 and fac[0][0] % 4 == 3)
            is_pp_7mod8 = (len(fac) == 1 and fac[0][0] % 8 == 7)
            is_pp_3mod8 = (len(fac) == 1 and fac[0][0] % 8 == 3)
            if (sv >= 2) != is_pp_3mod4:
                fail(f"Claim 3: sv>=2 mismatch at u={u}")
            if (sv == 2) != is_pp_7mod8:
                fail(f"Claim 3: sv==2 mismatch at u={u}")
            if (sv >= 3) != is_pp_3mod8:
                fail(f"Claim 3: sv>=3 mismatch at u={u}")
    return f"Claim 3 (odd-part formula & stepVal classification, odd u <= {u_limit}): HOLDS"


def check_claim4_known_and_transients() -> str:
    # Known cycles: 2^l * q for q in {2,3,5,7,35,47}, l >= 1
    for q in (2, 3, 5, 7, 35, 47):
        for l in range(1, 6):
            m = (1 << l) * q
            if g(g(m)) != 2 * m:
                fail(f"Claim 4: g(g({m})) = {g(g(m))} != {2 * m}")
    # Transient family 2^a * 3^b for a >= 1, b >= 1 -> g^[b](2^a * 3^b) == 2^(a + 2*b)
    for a in range(1, 6):
        for b in range(1, 7):
            x = (1 << a) * (3 ** b)
            for _ in range(b):
                x = g(x)
            expected = 1 << (a + 2 * b)
            if x != expected:
                fail(f"Claim 4: g^[{b}](2^{a}*3^{b}) = {x} != {expected}")
    return "Claim 4 (Cambie family {2,3,5,7,35,47} & transient family 2^a*3^b): HOLDS"


def check_claim5_r2_structure(u_limit: int = 10000) -> str:
    # Claim 5:
    # - For even m >= 4: g(g(m)) == 2*m iff phi(m) + phi(m + phi(m)) == m
    # - For odd u >= 3 up to u_limit:
    #   g(g(2*u)) == 4*u iff u == 3 or (u == p prime == 7 mod 8 and 3*phi((3p-1)//4) == 2*((3p-1)//4 + 1))
    #                        or (3*phi(u) == 2*(u+1) and (4*u+1)%3 == 0 and is_prime((4*u+1)//3))
    # - Every odd M <= u_limit solving 3*phi(M) == 2*(M+1) satisfies gcd(M, phi(M)) == 1 (cyclic & squarefree)
    for u in range(3, u_limit + 1, 2):
        m = 2 * u
        ph_m = totient(m)
        lhs = (g(g(m)) == 2 * m)
        eq_phi = (ph_m + totient(m + ph_m) == m)
        if lhs != eq_phi:
            fail(f"Claim 5: r=2 totient equivalence failed at m={m}")
        rhs = (u == 3)
        if is_prime(u) and u % 8 == 7:
            M = (3 * u - 1) // 4
            if 3 * totient(M) == 2 * (M + 1):
                rhs = True
        if 3 * totient(u) == 2 * (u + 1):
            if math.gcd(u, totient(u)) != 1:
                fail(f"Claim 5: odd solution M={u} not cyclic!")
            if (4 * u + 1) % 3 == 0 and is_prime((4 * u + 1) // 3):
                rhs = True
        if lhs != rhs:
            fail(f"Claim 5: r=2 structure mismatch at u={u}: lhs={lhs}, rhs={rhs}")
    return f"Claim 5 (r=2 totient equivalence, prime/cyclic structure, odd u <= {u_limit}): HOLDS"


def check_claim6_r2_omega_le_5() -> str:
    # Exact enumeration of all odd squarefree cyclic M with 3*phi(M) = 2*(M+1) and omega(M) <= 5
    all_sols: dict[int, list[int]] = {}
    for k in range(1, 6):
        sols: list[int] = []

        def dfs(idx: int, min_p: int, prod_p: int, prod_pm1: int, ps: list[int]) -> None:
            rem = k - idx
            if 3 * prod_pm1 <= 2 * prod_p:
                return
            if rem == 1:
                num = 3 * prod_pm1 + 2
                den = 3 * prod_pm1 - 2 * prod_p
                if num % den == 0:
                    q = num // den
                    if q >= min_p and is_prime(q) and all((q - 1) % r != 0 for r in ps):
                        M = prod_p * q
                        if 3 * totient(M) != 2 * (M + 1):
                            fail(f"Claim 6: internal mismatch M={M}")
                        sols.append(M)
                return
            q = min_p
            while 3 * prod_pm1 * ((q - 1) ** rem) < 2 * prod_p * (q ** rem) + 2:
                if is_prime(q) and all((q - 1) % r != 0 for r in ps):
                    dfs(idx + 1, q + 2, prod_p * q, prod_pm1 * (q - 1), ps + [q])
                q += 2

        dfs(0, 5, 1, 1, [])
        all_sols[k] = sorted(sols)

    expected = {1: [5], 2: [35], 3: [1295], 4: [1679615], 5: []}
    if all_sols != expected:
        fail(f"Claim 6: omega<=5 solutions {all_sols} != expected {expected}")
    # Verify primality of p = (4*M + 1)/3 for all 4 solutions
    if not is_prime((4 * 5 + 1) // 3):
        fail("Claim 6: p=7 should be prime")
    if not is_prime((4 * 35 + 1) // 3):
        fail("Claim 6: p=47 should be prime")
    if (4 * 1295 + 1) // 3 != 11 * 157:
        fail("Claim 6: p(1295) != 11*157")
    if (4 * 1679615 + 1) // 3 != 23 * 97369:
        fail("Claim 6: p(1679615) != 23*97369")
    return "Claim 6 (r=2 complete classification for omega(M) <= 5: M in {5,35} have prime partners): HOLDS"


def check_claim7_r_ge_3_bound(planted_bug: bool = False) -> str:
    # Exact Fraction verification of the exponent-independent p <= 10^60 lower bound for r >= 3!
    # 1. Explicit check for p = 7 and p = 23 (all e >= 1):
    # p = 7: M = 5, A = 47 < 49; hypothetical increasing step from 47 gives 7*47 + 6*23 = 467 > 7^3 (actual T(47) = 35)
    # p = 23: M = 17, A = 23*17 + 22*8 = 567 > 529 = 23^2, u1(e=1) = 25 > 23
    if not (25 > 23 and 23 * 17 + 22 * 8 > 23 * 23):
        fail("Claim 7: p=23 check failed")
    if not (7 * 5 + 6 * 2 == 47 and 47 + 46 // 2 > 49 and 7 * 47 + 6 * 23 > 7 ** 3):
        fail("Claim 7: p=7 check failed")

    # Build prime lists up to 500
    primes = [n for n in range(2, 500) if is_prime(n)]
    p_odd = [q for q in primes if q >= 3]
    p_ge5 = [q for q in primes if q >= 5]
    p_2mod3 = [q for q in primes if q >= 5 and q % 3 == 2]

    def primorial_and_ratio(plist: list[int], k: int) -> tuple[int, Fraction]:
        prod = 1
        rat = Fraction(1, 1)
        for q in plist[:k]:
            prod *= q
            rat *= Fraction(q - 1, q)
        return prod, rat

    # Range 1: 31 <= p <= 10^8 (no 3-adic split needed!)
    # M < 10^8: prod(p_ge5[:8]) > 10^8 => omega(M) <= 7
    # A < 10^16: prod(p_odd[:14]) > 10^16 => omega(A) <= 13
    P0_next, _ = primorial_and_ratio(p_ge5, 8)
    _, r0 = primorial_and_ratio(p_ge5, 7)
    P1_next, _ = primorial_and_ratio(p_odd, 14)
    _, r1 = primorial_and_ratio(p_odd, 13)
    if not (P0_next > 10 ** 8 and P1_next > 10 ** 16):
        fail("Claim 7 Range 1 primorials too small")
    lhs1 = (1 + r0 * Fraction(30, 31) / 2) * (1 + r1 * Fraction(30, 31) / 2)
    rhs1 = Fraction(4 * 31, 3 * 31 - 1)
    if not (lhs1 > rhs1):
        fail(f"Claim 7 Range 1 inequality failed: {lhs1} <= {rhs1}")

    # Range 2: 10^8 < p <= 10^60 (using 3-adic dichotomy!)
    bound_exp = 65 if planted_bug else 60
    B = 10 ** bound_exp
    B2 = B * B
    plo = 10 ** 8
    rhs2 = Fraction(4 * plo, 3 * plo - 1)
    fac_p = Fraction(plo - 1, plo)

    # Case A: 3 nmid u_1 -> BOTH M (< B) and A (< B^2) use only primes >= 5
    # Find k0, k1 for B = 10^60 (using fixed k0=34, k1=60 to test!)
    P0A_next, _ = primorial_and_ratio(p_ge5, 35)
    _, r0A = primorial_and_ratio(p_ge5, 34)
    P1A_next, _ = primorial_and_ratio(p_ge5, 61)
    _, r1A = primorial_and_ratio(p_ge5, 60)
    if not (P0A_next > B and P1A_next > B2):
        fail(f"Claim 7 Range 2A primorials do not exceed 10^{bound_exp} / 10^{2 * bound_exp}")
    lhs2A = (1 + r0A * fac_p / 2) * (1 + r1A * fac_p / 2)
    if not (lhs2A > rhs2):
        fail(f"Claim 7 Range 2A inequality failed: {float(lhs2A)} <= {float(rhs2)}")

    # Case B: 3 | u_1 -> M (< B) uses only primes == 2 mod 3; A (< B^2) uses odd primes
    P0B_next, _ = primorial_and_ratio(p_2mod3, 31)
    _, r0B = primorial_and_ratio(p_2mod3, 30)
    P1B_next, _ = primorial_and_ratio(p_odd, 61)
    _, r1B = primorial_and_ratio(p_odd, 60)
    if not (P0B_next > B and P1B_next > B2):
        fail(f"Claim 7 Range 2B primorials do not exceed 10^{bound_exp} / 10^{2 * bound_exp}")
    lhs2B = (1 + r0B * fac_p / 2) * (1 + r1B * fac_p / 2)
    if not (lhs2B > rhs2):
        fail(f"Claim 7 Range 2B inequality failed: {float(lhs2B)} <= {float(rhs2)}")

    return (
        "Claim 7 (r>=3 exponent-independent bound p > 10^60 via 3-adic dichotomy; "
        f"Range1={float(lhs1):.6f}>{float(rhs1):.6f}, "
        f"Range2A={float(lhs2A):.6f}>{float(rhs2):.6f}, "
        f"Range2B={float(lhs2B):.6f}>{float(rhs2):.6f}): HOLDS"
    )


def run_self_test() -> None:
    # Planted failure 1: false claim that odd seeds become even after 1 step
    caught1 = False
    try:
        check_claim1_parity_and_small(limit=50, planted_bug=True)
    except SystemExit as e:
        caught1 = "Planted failure triggered" in str(e)
    if not caught1:
        fail("Self-test failed: planted parity bug was NOT caught!")

    # Planted failure 2: pushing fixed (k0=34, k1=60) primorial check to 10^65 must fail
    caught2 = False
    try:
        check_claim7_r_ge_3_bound(planted_bug=True)
    except SystemExit as e:
        caught2 = "Range 2A primorials do not exceed" in str(e)
    if not caught2:
        fail("Self-test failed: planted primorial bound bug was NOT caught!")

    print("SELF-TEST PASS: both planted failures caught deterministically.")


def main() -> None:
    parser = argparse.ArgumentParser(description="Check-first script for Erdos #411")
    parser.add_argument("--self-test", action="store_true", help="Run planted failure self-tests")
    args = parser.parse_args()

    if args.self_test:
        run_self_test()
        return

    results = [
        check_claim1_parity_and_small(),
        check_claim2_r1_impossibility(),
        check_claim3_odd_part_and_stepval(),
        check_claim4_known_and_transients(),
        check_claim5_r2_structure(),
        check_claim6_r2_omega_le_5(),
        check_claim7_r_ge_3_bound(),
    ]
    for line in results:
        print(line)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
