#!/usr/bin/env python3
"""Deterministic Gate-0 pure-Python verifier for Erdős #411 (Cambie variant).

Certifies with 100% exact integer/rational arithmetic (zero floating-point pass/fail decisions):
  1. Period-2 (r = 2) exhaustive classification of 3*phi(m) = 2*m + 2 for omega(m) <= 6
     and omega(m) = 8 with q_1 >= 7, plus p = 7, 23 impossibility for all r >= 3.
  2. Period r = 3 bottleneck prime lower bound: p > 10^695 (combining the 3-adic automaton
     with prime-chain valuation decay on M and non-dividing A', Y = 37).
  3. Period r = 4 bottleneck prime lower bound: p > 10^38000 (all 4 states of the 3-adic
     automaton + 3-chain-free A_1 + non-dividing A', Y = 37).
  4. Smooth single-step lower bounds (odd q, 3 !| q) for r = 3, 4, 5 and exact finite
     stress-tests of all structural lemmas (2-adic bottleneck, mod (p-1)/2 invariance,
     3-adic automaton transitions, prime-chain valuation decay).
"""
import hashlib
import json
import os
import sys
from math import isqrt

SCALE = 10**18
SHIFT = 10**18
LIMIT = 10**36
SIEVE_MAX = 900000
Y_SPLIT = 37


def need(ok, msg):
    if not ok:
        print(f"VIOLATION: {msg}", file=sys.stderr)
        raise SystemExit(10)


def sieve_primes(n):
    is_p = bytearray(b"\x01") * (n + 1)
    is_p[0] = 0
    is_p[1] = 0
    lim = isqrt(n)
    for i in range(2, lim + 1):
        if is_p[i]:
            start = i * i
            is_p[start : n + 1 : i] = b"\x00" * (((n - start) // i) + 1)
    primes = [i for i in range(2, n + 1) if is_p[i]]
    return primes, is_p


def is_prime_checked(n, is_p_table=None):
    need(n < 318665857834031151167461, "primality input outside certified range")
    if n < 2:
        return False
    if is_p_table is not None and n < len(is_p_table):
        return bool(is_p_table[n])
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in bases:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    # Sorenson and Webster, arXiv:1509.00864, Theorem 1.1.
    for a in bases:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        comp = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                comp = False
                break
        if comp:
            return False
    return True


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def pollard_brent(n):
    if (n & 1) == 0:
        return 2
    for c in range(1, 1000):
        y = 2
        r = 1
        q = 1
        g = 1
        x = 2
        ys = 2
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                lim = min(64, r - k)
                for _ in range(lim):
                    y = (y * y + c) % n
                    q = (q * abs(x - y)) % n
                g = gcd(q, n)
                k += lim
            r <<= 1
        if g == n:
            while True:
                ys = (ys * ys + c) % n
                g = gcd(abs(x - ys), n)
                if g > 1:
                    break
        if g != n:
            return g
    raise RuntimeError(f"Factorization failed for {n}")


def factor_int(n, is_p_table=None):
    facs = []
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97):
        while n % sp == 0:
            facs.append(sp)
            n //= sp
    stk = [n] if n > 1 else []
    while stk:
        cur = stk.pop()
        if cur == 1:
            continue
        if is_prime_checked(cur, is_p_table):
            facs.append(cur)
            continue
        d = pollard_brent(cur)
        stk.append(d)
        stk.append(cur // d)
    facs.sort()
    return facs


def exact_upper_ok(P, F, q, r):
    return 3 * F * ((q - 1) ** r) < 2 * P * (q**r) + 2


def compute_q_max(P, F, D, r):
    lo = max(3, (3 * F) // D)
    hi = (3 * r * F + 2) // D + 2
    while exact_upper_ok(P, F, hi, r):
        hi = hi * 2 + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if exact_upper_ok(P, F, mid, r):
            lo = mid
        else:
            hi = mid
    return lo if exact_upper_ok(P, F, lo, r) else 0


def solve_r2_exact(s, primes_ge5, is_p_table, min_q1=5):
    """Exact exhaustive solver for 3*phi(m) = 2*m + 2 with omega(m) = s and smallest prime >= min_q1."""
    sols = []
    nodes = [0]
    import bisect

    def gen_divs(pf, idx, cur, lim, out):
        if cur > lim:
            return
        if idx == len(pf):
            out.append(cur)
            return
        p, e = pf[idx]
        pw = 1
        for _ in range(e + 1):
            if cur * pw <= lim:
                gen_divs(pf, idx + 1, cur * pw, lim, out)
            else:
                break
            pw *= p

    def dfs(qs, P, F):
        nodes[0] += 1
        k = len(qs)
        r = s - k
        D = 3 * F - 2 * P
        if r == 1:
            num = 3 * F + 2
            if num % D == 0:
                q = num // D
                lb = min_q1 if not qs else qs[-1] + 2
                if q >= lb and is_prime_checked(q, is_p_table):
                    if all((q - 1) % p != 0 for p in qs):
                        sol = tuple(qs + [q])
                        need(3 * F * (q - 1) == 2 * P * q + 2, f"bad r=1 solution {sol}")
                        sols.append(sol)
            return
        q_min = max((3 * F) // D + 1, min_q1 if not qs else qs[-1] + 2)
        q_max = compute_q_max(P, F, D, r)
        if q_min > q_max:
            return
        if r == 2 and k >= 1:
            if q_max - q_min <= 2000 and q_max <= primes_ge5[-1]:
                i0 = bisect.bisect_left(primes_ge5, q_min)
                n_p = len(primes_ge5)
                while i0 < n_p and primes_ge5[i0] <= q_max:
                    q = primes_ge5[i0]
                    i0 += 1
                    if any((q - 1) % p == 0 for p in qs):
                        continue
                    D1 = D * q - 3 * F
                    num = 3 * F * (q - 1) + 2
                    if num % D1 != 0:
                        continue
                    t = num // D1
                    if t <= q or not is_prime_checked(t, is_p_table):
                        continue
                    if (t - 1) % q == 0 or any((t - 1) % p == 0 for p in qs):
                        continue
                    if 3 * F * (q - 1) * (t - 1) == 2 * P * q * t + 2:
                        sols.append(tuple(qs + [q, t]))
            else:
                d = D >> 1
                f = F >> 1
                N2 = (3 * P + 3) * f - P
                facs = factor_int(N2, is_p_table)
                pf = []
                for x in facs:
                    if pf and pf[-1][0] == x:
                        pf[-1] = (x, pf[-1][1] + 1)
                    else:
                        pf.append((x, 1))
                u_max = d * q_max - 3 * f
                u_min = max(1, d * q_min - 3 * f)
                divs = []
                gen_divs(pf, 0, 1, u_max, divs)
                for u in divs:
                    if u < u_min:
                        continue
                    v = N2 // u
                    if u >= v:
                        continue
                    if (u + 3 * f) % d != 0 or (v + 3 * f) % d != 0:
                        continue
                    q = (u + 3 * f) // d
                    t = (v + 3 * f) // d
                    if q < q_min or q > q_max:
                        continue
                    if not (is_prime_checked(q, is_p_table) and is_prime_checked(t, is_p_table)):
                        continue
                    if (t - 1) % q == 0 or any((q - 1) % p == 0 or (t - 1) % p == 0 for p in qs):
                        continue
                    if 3 * F * (q - 1) * (t - 1) == 2 * P * q * t + 2:
                        sols.append(tuple(qs + [q, t]))
            return

        need(q_max <= primes_ge5[-1], f"sieve too short for r2 search q_max={q_max}")
        i0 = bisect.bisect_left(primes_ge5, q_min)
        n_p = len(primes_ge5)
        while i0 < n_p and primes_ge5[i0] <= q_max:
            q = primes_ge5[i0]
            i0 += 1
            if any((q - 1) % p == 0 for p in qs):
                continue
            qs.append(q)
            dfs(qs, P * q, F * (q - 1))
            qs.pop()

    dfs([], 1, 1)
    sols.sort()
    return sols, nodes[0]


def verify_period2_certificate(primes_ge5, is_p_table):
    expected = {
        1: [(5,)],
        2: [(5, 7)],
        3: [(5, 7, 37)],
        4: [(5, 7, 37, 1297)],
        5: [],
        6: [],
    }
    node_counts = {}
    for s in range(1, 7):
        sols, cnt = solve_r2_exact(s, primes_ge5, is_p_table, min_q1=5)
        need(sols == expected[s], f"omega={s} solutions mismatch: got {sols}, expected {expected[s]}")
        node_counts[s] = cnt
    # Check primality of p = (4m+1)/3 for the 4 known solutions
    cambie_primes = []
    for s in range(1, 5):
        m = 1
        for q in expected[s][0]:
            m *= q
        need((4 * m + 1) % 3 == 0, f"3 does not divide 4m+1 for m={m}")
        p = (4 * m + 1) // 3
        if is_prime_checked(p, is_p_table):
            cambie_primes.append(p)
    need(cambie_primes == [7, 47], f"expected Cambie primes [7, 47], got {cambie_primes}")
    # Exhaustive omega = 8 with q_1 >= 7
    sols8_ge7, nodes8_ge7 = solve_r2_exact(8, primes_ge5, is_p_table, min_q1=7)
    need(sols8_ge7 == [], f"unexpected omega=8 q1>=7 solution: {sols8_ge7}")
    print(
        f"[Cert A] Period-2 exact enumeration PASS: omega<=6 nodes={node_counts}, "
        f"cambie_primes={cambie_primes}, omega=8(q1>=7) nodes={nodes8_ge7} sols=0"
    )
    return node_counts, nodes8_ge7


def primorial_lower_exact(plist, E):
    """Exact integer lower bound on phi(u)/u for u < 10^E with prime divisors in plist.

    Maintains invariant M * 10^K <= exact product of chosen primes and
    phi_s / SCALE <= exact product of (p-1)/p via integer floor division only.
    Stops at first p with (M * p) * 10^K >= 10^E, guaranteeing (prod_L q) * p >= 10^E.
    """
    M = 1
    K = 0
    phi_s = SCALE
    cnt = 0
    for p in plist:
        Mp = M * p
        if K >= E or (E - K <= 40 and Mp >= 10 ** (E - K)):
            return phi_s, cnt, p
        M = Mp
        while M >= LIMIT:
            M //= SHIFT
            K += 18
        phi_s = (phi_s * (p - 1)) // p
        cnt += 1
    need(False, f"sieve too short for E={E} (reached K={K})")
    return 0, 0, 0


def chain_free_subsets(cands, max_chain):
    """Generate all (S, ban) where S <= cands has no prime-divisibility chain of length > max_chain.

    ban = {q in S : longest chain in S ending at q has length == max_chain}.
    Any r > max(cands) with q | (r - 1) for q in ban would create a chain of length max_chain + 1.
    """
    valid = []

    def bt(idx, S, L_map, ban):
        if idx == len(cands):
            valid.append((tuple(S), tuple(ban)))
            return
        bt(idx + 1, S, L_map, ban)
        p = cands[idx]
        pm1 = p - 1
        for q in ban:
            if pm1 % q == 0:
                return
        lp = 1
        for q, lq in L_map:
            if pm1 % q == 0 and lq + 1 > lp:
                lp = lq + 1
        if lp > max_chain:
            return
        S.append(p)
        L_map.append((p, lp))
        ab = lp == max_chain
        if ab:
            ban.append(p)
        bt(idx + 1, S, L_map, ban)
        if ab:
            ban.pop()
        L_map.pop()
        S.pop()

    bt(0, [], [], [])
    return valid


def eval_cf_grouped_exact(subsets, p_gtY, E):
    """Exact integer lower bound over all chain-free small-prime subsets S_0 <= Y_SPLIT."""
    by_ban = {}
    for S, ban in subsets:
        by_ban.setdefault(ban, []).append(S)
    best_phi = SCALE + 1
    best_S = ()
    for ban, S_list in by_ban.items():
        pref_M = [1]
        pref_K = [0]
        pref_phi = [SCALE]
        allowed = []
        M = 1
        K = 0
        phi_s = SCALE
        if not ban:
            for r in p_gtY:
                allowed.append(r)
                M *= r
                while M >= LIMIT:
                    M //= SHIFT
                    K += 18
                phi_s = (phi_s * (r - 1)) // r
                pref_M.append(M)
                pref_K.append(K)
                pref_phi.append(phi_s)
                if K >= E + 5:
                    break
        else:
            for r in p_gtY:
                rm1 = r - 1
                skip = False
                for q in ban:
                    if rm1 % q == 0:
                        skip = True
                        break
                if skip:
                    continue
                allowed.append(r)
                M *= r
                while M >= LIMIT:
                    M //= SHIFT
                    K += 18
                phi_s = (phi_s * (r - 1)) // r
                pref_M.append(M)
                pref_K.append(K)
                pref_phi.append(phi_s)
                if K >= E + 5:
                    break
        need(K >= E, f"sieve too short for E={E} ban={ban} (reached K={K})")
        n_all = len(allowed)
        for S in S_list:
            p0_prod = 1
            p0_phi = SCALE
            for q in S:
                p0_prod *= q
                p0_phi = (p0_phi * (q - 1)) // q
            lo = 0
            hi = n_all - 1
            while lo < hi:
                mid = (lo + hi) // 2
                Km = pref_K[mid]
                if Km >= E or (E - Km <= 60 and p0_prod * pref_M[mid] * allowed[mid] >= 10 ** (E - Km)):
                    hi = mid
                else:
                    lo = mid + 1
            Km = pref_K[lo]
            ok_lo = Km >= E or (E - Km <= 60 and p0_prod * pref_M[lo] * allowed[lo] >= 10 ** (E - Km))
            need(ok_lo, f"binary search failed to certify prod >= 10^{E} for S={S}")
            tot_phi = (p0_phi * pref_phi[lo]) // SCALE
            if tot_phi < best_phi:
                best_phi = tot_phi
                best_S = S
    need(best_phi <= SCALE, f"no subset evaluated for E={E}")
    return best_phi, best_S


def check_product_exceeds_rhs(a_scaled_list, P0, label):
    """Exact integer verification of prod_i (1 + (1 - 1/P0) * (a_i / SCALE) / 2) > 4*P0 / (3*P0 - 1).

    Equivalent to:
      (3*P0 - 1) * prod_i (2*P0*SCALE + (P0 - 1)*a_i) > 4*P0 * (2*P0*SCALE)^k.
    """
    denom_step = 2 * P0 * SCALE
    lhs = 3 * P0 - 1
    rhs = 4 * P0
    for a_s in a_scaled_list:
        lhs *= denom_step + (P0 - 1) * a_s
        rhs *= denom_step
    # Compute human-readable float values alongside exact integer decision
    prod_f = 1.0
    for a_s in a_scaled_list:
        prod_f *= 1.0 + ((P0 - 1) / P0) * (a_s / (2.0 * SCALE))
    rhs_f = (4.0 * P0) / (3.0 * P0 - 1.0)
    margin_f = prod_f - rhs_f
    need(lhs > rhs, f"{label}: product {prod_f:.6f} <= RHS {rhs_f:.6f} (margin={margin_f:.6e})")
    return prod_f, rhs_f, margin_f


def verify_small_p_and_r3_r4(primes, E3=695, E4=38000):
    """Exact verification of p = 7, 23 impossibility, 31 <= p <= 10^8, r=3 > 10^E3, r=4 > 10^E4."""
    # Exact dynamic check of p = 7 and p = 23 exclusion for r >= 3:
    # For p=7: M=5; e=1 -> u1=7 (r=2); e=2 -> u1=47 with 4 !| phi(47); e>=3 -> u1=47*7^(e-2), u2=467*7^(e-3) > 7^e.
    # For p=23: M=17; e=1 -> u1=25 > 23; e>=2 -> u1=567*23^(e-2) > 23^e.
    for p in (7, 23):
        M = (3 * p - 1) // 4
        need(4 * M == 3 * p - 1, f"p={p} M not exact")
        # e = 1:
        u1_e1 = M + (M - 1) // 2
        if p == 7:
            need(u1_e1 == p, f"p={p} e=1 expected r=2 cycle")
        else:
            need(u1_e1 > p, f"p={p} e=1 did not overshoot")
        # e >= 2: u1 = p^(e-2) * (p*M + ((p-1)//2)*phi(M)), where M in {5, 17} is prime so phi(M) = M - 1
        c1 = p * M + ((p - 1) // 2) * (M - 1)
        if p == 23:
            need(c1 > p * p, f"p={p} e>=2 coefficient {c1} <= {p*p}")
        else:
            # p = 7: c1 = 47 (prime, 4 !| 46), so e=2 stops at u1=47 with s(47)=2;
            # for e>=3: u2 = 7^(e-3) * (7*c1 + ((7-1)//2)*(c1-1)) > 7^e
            need(((c1 - 1) % 4) == 2, f"p={p} e=2 expected 4 !| phi({c1})")
            c2 = p * c1 + ((p - 1) // 2) * (c1 - 1)
            need(c2 > p**3, f"p={p} e>=3 coefficient {c2} <= {p**3}")

    cands_ge5 = [p for p in primes if 5 <= p <= Y_SPLIT]
    cands_ge3 = [p for p in primes if 3 <= p <= Y_SPLIT]
    p_gtY = [p for p in primes if p > Y_SPLIT]
    p_ge5 = [p for p in primes if p >= 5]
    p_odd = [p for p in primes if p >= 3]
    p_2m3 = [p for p in primes if p >= 5 and p % 3 == 2]
    p_3_2m3 = [3] + p_2m3

    cf1_all = chain_free_subsets(cands_ge3, 1)
    cf1_no3 = [(S, ban) for S, ban in cf1_all if 3 not in S]
    cf1_h3 = [(S, ban) for S, ban in cf1_all if 3 in S]
    cf2_no3 = chain_free_subsets(cands_ge5, 2)
    need(len(cf1_no3) == 384 and len(cf1_h3) == 20 and len(cf2_no3) == 896, "unexpected subset counts at Y=37")

    # Regime 1: 31 <= p <= 10^8 (r=3 and r=4)
    P_sm = 31
    E_sm = 8
    a0_sm, _, _ = primorial_lower_exact(p_ge5, E_sm)
    a1_sm_odd, _, _ = primorial_lower_exact(p_odd, 2 * E_sm)
    b3_sm, _ = eval_cf_grouped_exact(cf1_all, p_gtY, 2 * E_sm)
    b4_sm, _ = eval_cf_grouped_exact(cf1_all, p_gtY, 3 * E_sm)
    r3_sm_p, r3_sm_rhs, _ = check_product_exceeds_rhs([a0_sm, b3_sm], P_sm, "r=3 [31, 10^8]")
    r4_sm_p, r4_sm_rhs, _ = check_product_exceeds_rhs([a0_sm, a1_sm_odd, b4_sm], P_sm, "r=4 [31, 10^8]")

    # Regime 2: 10^8 < p <= 10^E3 for r = 3 (3-Adic Automaton + 3-chain-free M + non-dividing A')
    P_lg = 10**8
    a0_3_2m3, _, _ = primorial_lower_exact(p_2m3, E3)
    a1_3_h3, s3_h3 = eval_cf_grouped_exact(cf1_h3, p_gtY, 2 * E3)
    r3_A_p, r3_rhs, r3_A_m = check_product_exceeds_rhs([a0_3_2m3, a1_3_h3], P_lg, f"r=3 CaseA(3|u1) E={E3}")

    a0_3_cf2, s3_cf2 = eval_cf_grouped_exact(cf2_no3, p_gtY, E3)
    a1_3_no3, s3_no3 = eval_cf_grouped_exact(cf1_no3, p_gtY, 2 * E3)
    r3_B_p, _, r3_B_m = check_product_exceeds_rhs([a0_3_cf2, a1_3_no3], P_lg, f"r=3 CaseB(3!|u1) E={E3}")

    # Regime 2: 10^8 < p <= 10^E4 for r = 4 (all 4 states of 3-Adic Automaton + 3-chain-free A1 + non-dividing A')
    a0_4_ge5, _, _ = primorial_lower_exact(p_ge5, E4)
    a0_4_2m3, _, _ = primorial_lower_exact(p_2m3, E4)
    a1_4_cf2, s4_cf2 = eval_cf_grouped_exact(cf2_no3, p_gtY, 2 * E4)
    a1_4_2m3, _, _ = primorial_lower_exact(p_2m3, 2 * E4)
    a1_4_odd, _, _ = primorial_lower_exact(p_odd, 2 * E4)
    a1_4_3_2m3, _, _ = primorial_lower_exact(p_3_2m3, 2 * E4)
    a2_4_no3, s4_no3 = eval_cf_grouped_exact(cf1_no3, p_gtY, 3 * E4)
    a2_4_h3, _ = eval_cf_grouped_exact(cf1_h3, p_gtY, 3 * E4)

    r4_NN_p, r4_rhs, r4_NN_m = check_product_exceeds_rhs([a0_4_ge5, a1_4_cf2, a2_4_no3], P_lg, f"r=4 NN E={E4}")
    r4_NY_p, _, _ = check_product_exceeds_rhs([a0_4_ge5, a1_4_2m3, a2_4_h3], P_lg, f"r=4 NY E={E4}")
    r4_YY_p, _, _ = check_product_exceeds_rhs([a0_4_2m3, a1_4_odd, a2_4_h3], P_lg, f"r=4 YY E={E4}")
    r4_YN_p, _, _ = check_product_exceeds_rhs([a0_4_2m3, a1_4_3_2m3, a2_4_no3], P_lg, f"r=4 YN E={E4}")

    print(
        f"[Cert B] r=3 p > 10^{E3} PASS (Y={Y_SPLIT}): [31,10^8]={r3_sm_p:.6f} > {r3_sm_rhs:.6f}; "
        f"CaseA(3|u1)={r3_A_p:.6f} (m={r3_A_m:.6e}), CaseB(3!|u1)={r3_B_p:.6f} (m={r3_B_m:.6e}) > {r3_rhs:.8f}"
    )
    print(
        f"[Cert C] r=4 p > 10^{E4} PASS (Y={Y_SPLIT}): [31,10^8]={r4_sm_p:.6f} > {r4_sm_rhs:.6f}; "
        f"NN={r4_NN_p:.6f} (m={r4_NN_m:.6e}), NY={r4_NY_p:.6f}, YY={r4_YY_p:.6f}, YN={r4_YN_p:.6f} > {r4_rhs:.8f}"
    )
    return {
        "r3_exp": E3,
        "r3_caseA_prod": f"{r3_A_p:.6f}",
        "r3_caseB_prod": f"{r3_B_p:.6f}",
        "r3_caseB_a0": f"{a0_3_cf2 / SCALE:.6f}",
        "r3_caseB_a1": f"{a1_3_no3 / SCALE:.6f}",
        "r4_exp": E4,
        "r4_NN_prod": f"{r4_NN_p:.6f}",
        "r4_NY_prod": f"{r4_NY_p:.6f}",
        "r4_YY_prod": f"{r4_YY_p:.6f}",
        "r4_YN_prod": f"{r4_YN_p:.6f}",
        "r4_NN_a0": f"{a0_4_ge5 / SCALE:.6f}",
        "r4_NN_a1": f"{a1_4_cf2 / SCALE:.6f}",
        "r4_NN_a2": f"{a2_4_no3 / SCALE:.6f}",
        "rhs_large": f"{r4_rhs:.8f}",
    }


def verify_smooth_thresholds_and_lemmas(primes, is_p_table):
    """Certify exact smooth-q1 (3 !| q1) single-step thresholds for r=3,4,5 and stress-test structural lemmas."""
    p_ge5 = [p for p in primes if p >= 5]
    # For odd q with 3 !| q and q < 10^E, certify (1 + phi(q)/(2q))^(r-1) > 4/3 via exact integer power:
    # 3 * (2*SCALE + a_s)^(r-1) > 4 * (2*SCALE)^(r-1)
    smooth_targets = [(3, 85), (4, 1809), (5, 34633)]
    smooth_info = {}
    for r, E in smooth_targets:
        a_s, cnt, next_p = primorial_lower_exact(p_ge5, E)
        lhs = 3 * ((2 * SCALE + a_s) ** (r - 1))
        rhs = 4 * ((2 * SCALE) ** (r - 1))
        ratio_f = (1.0 + a_s / (2.0 * SCALE)) ** (r - 1)
        need(lhs > rhs, f"smooth threshold failed for r={r}, E={E}: (1+a/2)^(r-1)={ratio_f:.6f}")
        smooth_info[r] = (E, cnt, next_p, ratio_f)

    # Exact finite stress-test of structural lemmas on odd u in [3, 2001]
    def phi_small(n):
        res = n
        tmp = n
        d = 2
        while d * d <= tmp:
            if tmp % d == 0:
                while tmp % d == 0:
                    tmp //= d
                res -= res // d
            d += 1 if d == 2 else 2
        if tmp > 1:
            res -= res // tmp
        return res

    def factor_map(n):
        fm = {}
        tmp = n
        d = 2
        while d * d <= tmp:
            while tmp % d == 0:
                fm[d] = fm.get(d, 0) + 1
                tmp //= d
            d += 1 if d == 2 else 2
        if tmp > 1:
            fm[tmp] = fm.get(tmp, 0) + 1
        return fm

    bot_checks = 0
    three_en = 0
    three_ex = 0
    chain_checks = 0
    inv_checks = 0
    for u in range(3, 2002, 2):
        ph = phi_small(u)
        fm = factor_map(u)
        s2 = 0
        val = 2 * u + ph
        while (val & 1) == 0:
            val >>= 1
            s2 += 1
        is_pp34 = (len(fm) == 1) and (next(iter(fm)) % 4 == 3)
        need((s2 >= 2) == is_pp34, f"2-adic bottleneck failed at u={u}")
        bot_checks += 1
        if s2 == 1:
            u_next = u + (ph >> 1)
            fm_next = factor_map(u_next)
            # 3-Adic Automaton checks
            if (u % 3 != 0) and (u_next % 3 == 0):
                need(all(q % 3 != 1 for q in fm), f"3-entry failed at u={u}")
                three_en += 1
            if (u % 3 == 0) and (u_next % 3 != 0):
                need(fm.get(3, 0) == 1 and all(q % 3 != 1 for q in fm), f"3-exit failed at u={u}")
                three_ex += 1
            # Prime-Chain Valuation Decay check: for every chain q1|(q2-1)|... in fm,
            # every non-terminal q_j satisfies v_{q_j}(u_next) >= v_{q_j}(u), and terminal loses <= 1
            ps = sorted(fm.keys())
            for q in ps:
                has_child = any((q2 - 1) % q == 0 for q2 in ps if q2 > q)
                vq_u = fm[q]
                vq_n = fm_next.get(q, 0)
                if has_child:
                    need(vq_n >= vq_u, f"chain non-terminal dropped at u={u}, q={q}")
                else:
                    need(vq_n >= vq_u - 1, f"chain terminal dropped >1 at u={u}, q={q}")
                chain_checks += 1
            # mod (p-1)/2 invariance check for every prime p | u
            for p in ps:
                if p >= 7:
                    need((u_next - u) % ((p - 1) // 2) == 0, f"mod (p-1)/2 invariance failed at u={u}, p={p}")
                    inv_checks += 1

    print(
        f"[Cert D] Smooth thresholds PASS (r=3:10^85, r=4:10^1809, r=5:10^34633); "
        f"Lemma stress-tests PASS (bottleneck={bot_checks}, three_entries={three_en}, three_exits={three_ex}, "
        f"chain_decay={chain_checks}, mod_invariance={inv_checks})"
    )
    return {
        "smooth_r3_exp": "85",
        "smooth_r4_exp": "1809",
        "smooth_r5_exp": "34633",
        "lemma_bot_checks": str(bot_checks),
        "lemma_chain_checks": str(chain_checks),
        "lemma_inv_checks": str(inv_checks),
    }


def run_all(E3=695, E4=38000):
    primes, is_p_table = sieve_primes(SIEVE_MAX)
    primes_ge5 = [p for p in primes if p >= 5]
    nodes_r2, nodes8_ge7 = verify_period2_certificate(primes_ge5, is_p_table)
    r34_data = verify_small_p_and_r3_r4(primes, E3=E3, E4=E4)
    smooth_data = verify_smooth_thresholds_and_lemmas(primes, is_p_table)
    print("ALL CERTIFICATES PASS")
    constants = {
        "r2_omega5_nodes": str(nodes_r2[5]),
        "r2_omega6_nodes": str(nodes_r2[6]),
        "r2_omega8_q1ge7_nodes": str(nodes8_ge7),
        "y_split": str(Y_SPLIT),
    }
    for k, v in r34_data.items():
        constants[k] = str(v)
    for k, v in smooth_data.items():
        constants[k] = str(v)
    return constants


def run_self_test():
    """Direction-aware planted violation (tightening E3 from 695 to 800 must exit 10) + positive control."""
    primes, _ = sieve_primes(20000)
    # 1. Planted violation: test E3 = 800 (bound insufficient at Y=37 -> CaseB = 1.329665 < 4/3)
    try:
        cands_ge5 = [p for p in primes if 5 <= p <= Y_SPLIT]
        cands_ge3 = [p for p in primes if 3 <= p <= Y_SPLIT]
        p_gtY = [p for p in primes if p > Y_SPLIT]
        cf1_no3 = [(S, b) for S, b in chain_free_subsets(cands_ge3, 1) if 3 not in S]
        cf2_no3 = chain_free_subsets(cands_ge5, 2)
        a0, _ = eval_cf_grouped_exact(cf2_no3, p_gtY, 800)
        a1, _ = eval_cf_grouped_exact(cf1_no3, p_gtY, 1600)
        check_product_exceeds_rhs([a0, a1], 10**8, "planted_r3_E800")
    except SystemExit as exc:
        if exc.code != 10:
            raise SystemExit(1)
    else:
        print("ERROR: planted violation E3=800 did not trigger exit 10", file=sys.stderr)
        raise SystemExit(1)

    # 2. Positive control: restore E3 = 695 on the exact same real verification functions
    a0_ok, _ = eval_cf_grouped_exact(cf2_no3, p_gtY, 695)
    a1_ok, _ = eval_cf_grouped_exact(cf1_no3, p_gtY, 1390)
    p_ok, rhs_ok, _ = check_product_exceeds_rhs([a0_ok, a1_ok], 10**8, "control_r3_E695")
    print(f"control_r3_E695={p_ok:.6f} > {rhs_ok:.8f}")
    print("CONTROL_OK")


def main():
    if "--self-test" in sys.argv:
        run_self_test()
        return
    constants = run_all(E3=695, E4=38000)
    if "--write-constants" in sys.argv:
        idx = sys.argv.index("--write-constants")
        out_path = sys.argv[idx + 1]
        with open(os.path.abspath(__file__), "rb") as fh:
            sha = hashlib.sha256(fh.read()).hexdigest()
        payload = {
            "script": os.path.basename(__file__),
            "script_sha256": sha,
            "constants": constants,
        }
        with open(out_path, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=2, sort_keys=True)
            fh.write("\n")
        print("Wrote constants")


if __name__ == "__main__":
    main()
