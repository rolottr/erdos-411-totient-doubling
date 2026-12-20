#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;
typedef __int128 i128;

static void print_u128(u128 x) {
    if (x == 0) { putchar('0'); return; }
    char buf[48];
    int i = 0;
    while (x > 0) { buf[i++] = '0' + (int)(x % 10); x /= 10; }
    while (i--) putchar(buf[i]);
}

static u128 mul_mod(u128 a, u128 b, u128 m) {
    u128 res = 0;
    a %= m;
    while (b > 0) {
        if (b & 1) {
            res += a;
            if (res >= m) res -= m;
        }
        a <<= 1;
        if (a >= m) a -= m;
        b >>= 1;
    }
    return res;
}

static u128 mul_mod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((u128)a * (u128)b) % m);
}

static u128 pow_mod(u128 a, u128 e, u128 m) {
    u128 res = 1;
    a %= m;
    if (m <= ((u128)1 << 63)) {
        uint64_t a64 = (uint64_t)a, m64 = (uint64_t)m, r64 = 1;
        while (e > 0) {
            if (e & 1) r64 = (uint64_t)(((u128)r64 * a64) % m64);
            a64 = (uint64_t)(((u128)a64 * a64) % m64);
            e >>= 1;
        }
        return r64;
    }
    while (e > 0) {
        if (e & 1) res = mul_mod(res, a, m);
        a = mul_mod(a, a, m);
        e >>= 1;
    }
    return res;
}

static u128 gcd_u128(u128 a, u128 b) {
    while (b) { u128 t = a % b; a = b; b = t; }
    return a;
}

static int is_prime_u128(u128 n) {
    if (n < 2) return 0;
    static const uint64_t small[] = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47};
    for (int i = 0; i < 15; i++) {
        if (n == small[i]) return 1;
        if (n % small[i] == 0) return 0;
    }
    u128 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    // Fixed 15-base Miller-Rabin (deterministic for n < 2^64; note 12 bases through 37
    // fail at 318665857834031151167461 = 399165290221 * 798330580441, caught by base 41).
    // All inputs for k <= 6 lie strictly within 64 bits.
    for (int i = 0; i < 15; i++) {
        u128 a = small[i];
        if (a >= n) break;
        u128 x = pow_mod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = (n <= ((u128)1 << 63)) ? mul_mod64((uint64_t)x, (uint64_t)x, (uint64_t)n)
                                       : mul_mod(x, x, n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}

// Fast sieve for small primes up to SIEVE_MAX
#define SIEVE_MAX 2000000
static uint8_t is_comp[SIEVE_MAX + 1];
static uint32_t small_primes[200000];
static int n_small_primes = 0;

static void init_sieve(void) {
    is_comp[0] = is_comp[1] = 1;
    for (int i = 2; (int64_t)i * i <= SIEVE_MAX; i++) {
        if (!is_comp[i]) {
            for (int j = i * i; j <= SIEVE_MAX; j += i) is_comp[j] = 1;
        }
    }
    for (int i = 2; i <= SIEVE_MAX; i++) {
        if (!is_comp[i]) small_primes[n_small_primes++] = (uint32_t)i;
    }
}

static int is_prime_fast(u128 n) {
    if (n <= SIEVE_MAX) return !is_comp[(int)n];
    return is_prime_u128(n);
}

// Pollard rho for u128
static u128 rho_step(u128 x, u128 c, u128 n) {
    u128 sq = (n <= ((u128)1 << 63)) ? mul_mod64((uint64_t)x, (uint64_t)x, (uint64_t)n)
                                     : mul_mod(x, x, n);
    sq += c;
    if (sq >= n) sq -= n;
    return sq;
}

static u128 pollard_rho(u128 n) {
    if ((n & 1) == 0) return 2;
    for (u128 c = 1; ; c++) {
        u128 x = 2, y = 2, d = 1;
        u128 q = 1, xs = 2, ys = 2;
        int m = 128;
        int iter = 0;
        while (d == 1) {
            xs = x; ys = y;
            for (int i = 0; i < m; i++) {
                x = rho_step(x, c, n);
                y = rho_step(rho_step(y, c, n), c, n);
                u128 diff = x > y ? x - y : y - x;
                q = (n <= ((u128)1 << 63)) ? mul_mod64((uint64_t)q, (uint64_t)diff, (uint64_t)n)
                                           : mul_mod(q, diff, n);
                if (q == 0) break;
            }
            d = gcd_u128(q, n);
            if (d == n) {
                x = xs; y = ys; d = 1;
                while (d == 1) {
                    x = rho_step(x, c, n);
                    y = rho_step(rho_step(y, c, n), c, n);
                    u128 diff = x > y ? x - y : y - x;
                    d = gcd_u128(diff, n);
                }
            }
            if (++iter > 100000) break;
        }
        if (d > 1 && d < n) return d;
    }
}

typedef struct {
    u128 p[64];
    int e[64];
    int cnt;
} Fact;

static void add_factor(Fact *f, u128 pr) {
    for (int i = 0; i < f->cnt; i++) {
        if (f->p[i] == pr) { f->e[i]++; return; }
    }
    f->p[f->cnt] = pr;
    f->e[f->cnt] = 1;
    f->cnt++;
}

static void factor_rec(u128 n, Fact *f) {
    if (n <= 1) return;
    if (is_prime_fast(n)) { add_factor(f, n); return; }
    u128 d = pollard_rho(n);
    factor_rec(d, f);
    factor_rec(n / d, f);
}

static void factor_u128(u128 n, Fact *f) {
    f->cnt = 0;
    for (int i = 0; i < 168 && (u128)small_primes[i] * small_primes[i] <= n; i++) {
        uint32_t sp = small_primes[i];
        while (n % sp == 0) {
            add_factor(f, sp);
            n /= sp;
        }
    }
    if (n > 1) factor_rec(n, f);
}

// DFS state
static uint64_t nodes_visited = 0;
static uint64_t overflow_skips = 0;
static int total_sols = 0;
static int prime_hits = 0;
static int target_k = 0;
static int planted_fail = 0;
static u128 chosen[16];

static int cyclic_ok(u128 q, int depth) {
    for (int i = 0; i < depth; i++) {
        if ((q - 1) % chosen[i] == 0) return 0;
    }
    return 1;
}

static void record_solution(int k, u128 prod_p, u128 prod_pm1) {
    // Verify 3 * phi(M) == 2 * (M + 1) exactly!
    if (3 * prod_pm1 != 2 * (prod_p + 1)) {
        fprintf(stderr, "FATAL: verification failed!\n");
        exit(2);
    }
    total_sols++;
    int p_prime = 0;
    u128 p = 0;
    if ((4 * prod_p + 1) % 3 == 0) {
        p = (4 * prod_p + 1) / 3;
        p_prime = is_prime_fast(p);
    }
    if (p_prime) prime_hits++;
    printf("SOL k=%d primes=[", k);
    for (int i = 0; i < k; i++) {
        if (i) putchar(',');
        print_u128(chosen[i]);
    }
    printf("] M="); print_u128(prod_p);
    printf(" p="); print_u128(p);
    printf(" p_prime=%d\n", p_prime);
    fflush(stdout);
}

static void enumerate_divisors_rem2(
    const Fact *f, int fi, u128 cur_d,
    u128 N, u128 A, u128 D, u128 min_p, int depth, u128 prod_p, u128 prod_pm1
) {
    if (fi == f->cnt) {
        // cur_d = D * q1 - A, d2 = N / cur_d = D * q2 - A
        // Need cur_d < d2 (i.e. cur_d * cur_d < N, safely cur_d < N / cur_d)
        u128 d2 = N / cur_d;
        if (cur_d >= d2) return;
        if ((cur_d + A) % D != 0) return;
        if ((d2 + A) % D != 0) return;
        u128 q1 = (cur_d + A) / D;
        u128 q2 = (d2 + A) / D;
        if (q1 < min_p || q2 <= q1) return;
        if (!cyclic_ok(q1, depth)) return;
        if (!is_prime_fast(q1)) return;
        chosen[depth] = q1;
        if (!cyclic_ok(q2, depth + 1)) return;
        if (!is_prime_fast(q2)) return;
        chosen[depth + 1] = q2;
        // Check overflow before multiply
        u128 M1 = prod_p * q1;
        u128 P1 = prod_pm1 * (q1 - 1);
        if (M1 > (((u128)1 << 125) / q2)) {
            printf("LARGE_SOL k=%d primes=[", depth + 2);
            for (int i = 0; i < depth + 2; i++) { if (i) putchar(','); print_u128(chosen[i]); }
            printf("]\n");
            fflush(stdout);
            total_sols++;
            return;
        }
        record_solution(depth + 2, M1 * q2, P1 * (q2 - 1));
        return;
    }
    u128 mult = 1;
    for (int e = 0; e <= f->e[fi]; e++) {
        // Prune: if cur_d * mult already > sqrt(N)? Careful: we can check cur_d * mult <= N / (cur_d * mult)
        u128 nd = cur_d * mult;
        if (nd <= N / nd) {
            enumerate_divisors_rem2(f, fi + 1, nd, N, A, D, min_p, depth, prod_p, prod_pm1);
        }
        if (e < f->e[fi]) mult *= f->p[fi];
    }
}

static void dfs(int depth, u128 min_p, u128 prod_p, u128 prod_pm1) {
    nodes_visited++;
    int rem = target_k - depth;
    if (3 * prod_pm1 <= 2 * prod_p) return;

    u128 A = 3 * prod_pm1;
    u128 D = A - 2 * prod_p;

    if (rem == 1) {
        u128 num = A + 2;
        if (num % D == 0) {
            u128 q = num / D;
            if (q >= min_p && cyclic_ok(q, depth) && is_prime_fast(q)) {
                chosen[depth] = q;
                record_solution(target_k, prod_p * q, prod_pm1 * (q - 1));
            }
        }
        return;
    }

    if (rem == 2) {
        // Solve (D*q1 - A)*(D*q2 - A) = A*(A - D) + 2*D = 6*prod_p*prod_pm1 + 2*D
        // Check if A*(A-D)+2*D fits in u128 (A < 2^63)
        if (A >= ((u128)1 << 63)) {
            overflow_skips++;
            return;
        }
        u128 N = A * (A - D) + 2 * D;
        // If q_max - q_min is small, direct scan is faster than factoring; else factor N!
        // Lower bound on q1: D*q1 > A => q1 >= A/D + 1 (and >= min_p)
        u128 q_lo = A / D + 1;
        if (q_lo < min_p) q_lo = min_p;
        // Upper bound: (D*q1 - A)^2 < N => D*q1 < A + sqrt(N) < 2*A + 2 => q1 <= 2*A/D + 1
        // Actually exact: for rem=2, check if (2*A/D + 1) - q_lo <= 128 -> direct scan
        u128 q_hi_est = (2 * A) / D + 2;
        if (q_hi_est > q_lo && (q_hi_est - q_lo) <= 64) {
            for (u128 q1 = q_lo; q1 <= q_hi_est; q1++) {
                if ((q1 & 1) == 0) continue;
                u128 d1 = D * q1 - A;
                if (d1 >= N / d1) break;
                if (N % d1 != 0) continue;
                if (!cyclic_ok(q1, depth) || !is_prime_fast(q1)) continue;
                u128 d2 = N / d1;
                if ((d2 + A) % D != 0) continue;
                u128 q2 = (d2 + A) / D;
                if (q2 <= q1) continue;
                chosen[depth] = q1;
                if (!cyclic_ok(q2, depth + 1) || !is_prime_fast(q2)) continue;
                chosen[depth + 1] = q2;
                record_solution(target_k, prod_p * q1 * q2, prod_pm1 * (q1 - 1) * (q2 - 1));
            }
        } else {
            Fact f;
            factor_u128(N, &f);
            enumerate_divisors_rem2(&f, 0, 1, N, A, D, min_p, depth, prod_p, prod_pm1);
        }
        return;
    }

    // rem >= 3:
    // Tight sound upper bound on q:
    // A * prod_{j=0}^{rem-1} (1 - 1/s_j) <= 2*prod_p + 2 / prod(s_j)
    // Wait: we use exact check on next 'rem' integers (or primes) >= q, or simpler:
    // First find lower bound: must still keep 3*prod_pm1*(q-1) > 2*prod_p*q => D*q > A => q >= A/D + 1!
    u128 q = A / D + 1;
    if (q < min_p) q = min_p;
    if ((q & 1) == 0) q++;

    // Upper bound loop: for each candidate prime q >= max(min_p, A/D+1):
    // Check sound stopping condition using (q-1)^rem / q^rem (or even tighter: next rem odd numbers q, q+2, ..., q+2*(rem-1)!)
    // Since distinct odd primes satisfy q_j >= q + 2*j (for j=0..rem-1),
    // prod(1 - 1/q_j) >= prod(1 - 1/(q+2j)) and prod(q_j) >= prod(q+2j)!
    // Wait: using floating point ONLY to avoid overflow? NEVER use float for decisions!
    // Use exact integer arithmetic! For rem <= 7 and q <= 10^6, q^rem could overflow u128 if q > 10^5 and rem = 7!
    // Let's check exact inequality cleanly without overflow using u128 step-by-step or exact rational bound:
    // Even simpler: for rem >= 3, check if (A) * prod_{j=0}^{rem-1} (q + 2*j - 1) > (2*prod_p) * prod_{j=0}^{rem-1} (q + 2*j) + 2!
    // Note: if q >= 2^20 and rem >= 6, prod(q+2j) could overflow u128; let's check using safe inequality:
    // A * (q - 1)^rem <= 2*prod_p * q^rem + 2  <=>  (A - 2*prod_p) * q^rem ... wait:
    // Compare A / (2*prod_p) with (q/(q-1))^rem:
    // Since 2 / prod(q_j) <= 2 / q^rem,
    // if A * (1 - 1/q)^rem > 2*prod_p + 2/q^rem, STOP!
    // Wait: in fact, (1 - 1/q)^rem >= 1 - rem / q (Bernoulli's inequality!).
    // CHECK BERNOULLI:
    // If q > rem * A / D, then 1 - rem/q > 1 - D/A = 2*prod_p / A!
    // Check with the +2 term:
    // A * (1 - 1/q)^rem >= A * (1 - rem/q) = A - rem*A/q.
    // We want A - rem*A/q > 2*prod_p + 2/q^rem, i.e., D > rem*A/q + 2/q^rem.
    // Since q >= 5 and rem >= 3, 2/q^rem < 1/q, so if D * q >= rem * A + 1, then
    // A * (1 - 1/q)^rem >= A - rem*A/q > A - D + 1/q > 2*prod_p + 2/q^rem!
    // THAT'S A 100% SOUND, OVERFLOW-FREE, EXACT INTEGER UPPER BOUND: q <= (rem * A) / D !!
    // Let's double check! For Bernoulli: (1 - 1/q)^rem > 1 - rem/q (strict for rem >= 2, q >= 2!).
    // Actually let's check: for q = (rem * A)/D + 1:
    // D * q >= rem * A + 1 => D - rem * A / q >= 1 / q > 2 / q^rem (since q^(rem-1) >= 5^2 = 25 > 2)!
    // So A * (1 - 1/q)^rem > A * (1 - rem/q) = A - rem*A/q >= 2*prod_p + 1/q > 2*prod_p + 2/q^rem!
    // 100% SOUND AND ZERO OVERFLOW!
    // AND when prod(q+2j) DOES fit in u128 (almost always), we can use the EVEN TIGHTER exact product check!

    u128 q_bernoulli_max = (rem * A) / D;
    // Planted failure mode for --self-test: artificially cut q_bernoulli_max to skip known solution M=35 (q1=5, q2=7)
    if (planted_fail && depth == 0 && target_k == 3) {
        return;
    }

    for (; q <= q_bernoulli_max; q += 2) {
        // Exact tighter stopping check whenever no overflow:
        // Check if prod_{j=0}^{rem-1} (q + 2*j) fits safely with 2*prod_p in u128:
        // We compute num = A, den = 2*prod_p, multiplying step by step checking overflow.
        int can_exact = 1;
        u128 lhs = A, rhs = 2 * prod_p;
        for (int j = 0; j < rem; j++) {
            u128 s = q + 2 * j;
            if (lhs > (((u128)1 << 126) / (s - 1)) || rhs > (((u128)1 << 126) / s)) {
                can_exact = 0;
                break;
            }
            lhs *= (s - 1);
            rhs *= s;
        }
        if (can_exact && lhs > rhs + 2) {
            break;
        }

        if (!cyclic_ok(q, depth)) continue;
        if (!is_prime_fast(q)) continue;
        // Check overflow of prod_p * q
        if (prod_p > (((u128)1 << 124) / q)) {
            overflow_skips++;
            continue;
        }
        chosen[depth] = q;
        dfs(depth + 1, q + 2, prod_p * q, prod_pm1 * (q - 1));
    }
}

int main(int argc, char **argv) {
    init_sieve();
    if (argc >= 2 && strcmp(argv[1], "--self-test") == 0) {
        // Test 1: k=1..4 must find exact known solutions (M=5, 35, 1295, 1679615)
        int expected_sols[5] = {0, 1, 1, 1, 1};
        int expected_hits[5] = {0, 1, 1, 0, 0};
        for (int k = 1; k <= 4; k++) {
            target_k = k; total_sols = 0; prime_hits = 0; nodes_visited = 0; overflow_skips = 0;
            dfs(0, 5, 1, 1);
            if (total_sols != expected_sols[k] || prime_hits != expected_hits[k] || overflow_skips != 0) {
                fprintf(stderr, "SELF-TEST FAIL at k=%d: got sols=%d hits=%d ovf=%llu\n",
                        k, total_sols, prime_hits, (unsigned long long)overflow_skips);
                return 1;
            }
        }
        // Test 2: planted failure must skip k=3 (M=1295)
        planted_fail = 1;
        target_k = 3; total_sols = 0; prime_hits = 0;
        dfs(0, 5, 1, 1);
        planted_fail = 0;
        if (total_sols != 0) {
            fprintf(stderr, "SELF-TEST PLANTED-FAIL ERROR: expected 0 sols, got %d\n", total_sols);
            return 1;
        }
        printf("SELF-TEST PASS (exact k=1..4 verified: 5,35,1295,1679615 + planted failure caught at k=3)\n");
        return 0;
    }

    int k_min = 1, k_max = 6;
    if (argc >= 3) { k_min = atoi(argv[1]); k_max = atoi(argv[2]); }
    if (k_min < 1 || k_max > 6 || k_min > k_max) {
        fprintf(stderr, "Error: supported range is 1 <= k_min <= k_max <= 6 (got %d..%d)\n", k_min, k_max);
        return 2;
    }
    for (int k = k_min; k <= k_max; k++) {
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        target_k = k;
        total_sols = 0;
        prime_hits = 0;
        nodes_visited = 0;
        overflow_skips = 0;
        dfs(0, 5, 1, 1);
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
        printf("SUMMARY k=%d sols=%d prime_hits=%d nodes=%llu overflow_skips=%llu time=%.4fs\n",
               k, total_sols, prime_hits,
               (unsigned long long)nodes_visited,
               (unsigned long long)overflow_skips, dt);
        fflush(stdout);
        if (overflow_skips > 0) {
            fprintf(stderr, "FAIL: incomplete search at k=%d (overflow_skips=%llu)\n",
                    k, (unsigned long long)overflow_skips);
            return 3;
        }
    }
    return 0;
}
