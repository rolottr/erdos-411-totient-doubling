#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

// Odd-only smallest prime factor table for odd numbers 2*k + 1 <= MAX_N.
// If spf[k] == 0, then 2*k + 1 is prime (for k >= 1).
// For MAX_N <= 2,000,000,000, sqrt(MAX_N) <= 44721 < 65535, so uint16_t is exact.
#define MAX_N 2000000000ULL
#define MAX_K (MAX_N / 2)

static uint16_t *spf = NULL;

static void build_spf(uint64_t max_n) {
    uint64_t max_k = max_n / 2;
    spf = (uint16_t *)calloc(max_k + 1, sizeof(uint16_t));
    if (!spf) {
        fprintf(stderr, "FATAL: calloc failed\n");
        exit(2);
    }
    for (uint64_t p = 3; p * p <= max_n; p += 2) {
        if (spf[p >> 1] == 0) {
            uint64_t start = p * p;
            for (uint64_t m = start; m <= max_n; m += 2 * p) {
                if (spf[m >> 1] == 0) spf[m >> 1] = (uint16_t)p;
            }
        }
    }
}

static inline uint64_t phi_odd(uint64_t u) {
    if (u <= 1) return u;
    uint64_t res = u;
    uint64_t x = u;
    while (x > 1) {
        uint64_t p = spf[x >> 1];
        if (p == 0) p = x;
        res = (res / p) * (p - 1);
        while (x % p == 0) x /= p;
    }
    return res;
}

static inline int step_T(uint64_t u, uint64_t *next_u) {
    uint64_t ph = phi_odd(u);
    uint64_t sn = 2 * u + ph;
    int v2 = __builtin_ctzll(sn);
    *next_u = sn >> v2;
    return v2 - 1; // v(u) = v_2(2u + phi(u)) - 1
}

// Mode 1: Direct unpruned search for all doubling cycles (satisfying the valuation budget)
// of length r >= 1 with min odd part <= direct_limit.
// Soundness:
// - If 1 is in the cycle, tested explicitly at u=1 -> {1, 3}.
// - Otherwise all cycle elements >= 3 have v(u_i) >= 0, sum v(u_i) = 1.
//   Starting at the minimum odd part u_0 <= direct_limit:
//   v(u_0)=...=v(u_{r-2})=0 (strictly increasing), v(u_{r-1})=1, T(u_{r-1})=u_0.
//   Since 4*u_0 = 2*u_{r-1} + phi(u_{r-1}) > 2*u_{r-1}, every u_i < 2*u_0 <= 2*direct_limit!
static int run_direct(uint64_t direct_limit, int planted_miss_35) {
    int hits = 0;
    // Check u = 1
    {
        uint64_t u1, u2;
        int v0 = step_T(1, &u1);
        int v1 = step_T(u1, &u2);
        if (u2 == 1 && v0 + v1 == 1) {
            printf("DIRECT_HIT r=2 min_u=1 cycle=[1,%llu]\n", (unsigned long long)u1);
            hits++;
        }
    }
    uint64_t limit_check = 2 * direct_limit;
    for (uint64_t u0 = 3; u0 <= direct_limit; u0 += 2) {
        if (planted_miss_35 && u0 == 35) continue;
        uint64_t cur = u0;
        int r = 0;
        while (1) {
            uint64_t nxt;
            int v = step_T(cur, &nxt);
            r++;
            if (v == 0) {
                if (nxt >= 2 * u0 || nxt > limit_check) break; // strictly exceeds max possible u_{r-1}
                cur = nxt;
            } else if (v == 1) {
                if (nxt == u0) {
                    printf("DIRECT_HIT r=%d min_u=%llu max_u=%llu\n",
                           r, (unsigned long long)u0, (unsigned long long)cur);
                    hits++;
                }
                break; // v_sum already >= 1; any further v>=1 gives v_sum>=2, and any v=0 strictly increases above nxt
            } else {
                break; // v >= 2 impossible outside {1,3}
            }
        }
    }
    return hits;
}

// Mode 2: Bottleneck prime-power search for all p^e <= pp_limit with p == 7 (mod 8) and ANY r >= 2.
// By the Lean-proved Universal Prime-Power Bottleneck Theorem, every cycle outside {1,3}
// has maximum odd part u_{r-1} = p^e (p == 7 mod 8, e >= 1), u_0 = p^{e-1}*(3p-1)/4 < p^e,
// and u_{i+1} = u_i + phi(u_i)/2 with 4 | phi(u_i) strictly increasing back to p^e.
static int run_bottleneck(uint64_t pp_limit, uint64_t *pp_tested) {
    int hits = 0;
    uint64_t tested = 0;
    for (uint64_t p = 7; p <= pp_limit; p += 8) {
        if (spf[p >> 1] != 0) continue; // not prime
        uint64_t m0 = (3 * p - 1) / 4;
        uint64_t pe = p;
        uint64_t u0 = m0;
        while (1) {
            tested++;
            uint64_t cur = u0;
            int r = 1;
            while (cur < pe) {
                uint64_t ph = phi_odd(cur);
                if ((ph & 3) != 0) break; // stepVal >= 2 -> total v >= 2
                cur = cur + (ph >> 1);
                r++;
            }
            if (cur == pe) {
                printf("BOTTLENECK_HIT r=%d p=%llu pe=%llu u0=%llu\n",
                       r, (unsigned long long)p, (unsigned long long)pe, (unsigned long long)u0);
                hits++;
            }
            if (pe > pp_limit / p) break;
            pe *= p;
            u0 *= p;
        }
    }
    *pp_tested = tested;
    return hits;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--self-test") == 0) {
        build_spf(200000);
        int h1 = run_direct(100000, 0);
        uint64_t tested = 0;
        int h2 = run_bottleneck(100000, &tested);
        if (h1 != 3 || h2 != 2) {
            fprintf(stderr, "SELF-TEST FAIL: expected direct=3 bottleneck=2, got %d %d\n", h1, h2);
            return 1;
        }
        int h_planted = run_direct(100000, 1);
        if (h_planted != 2) {
            fprintf(stderr, "SELF-TEST PLANTED-FAIL ERROR: expected 2, got %d\n", h_planted);
            return 1;
        }
        /* Verify exact expected odd-part cycle minima {1, 5, 35} and bottleneck {5, 35}. */
        uint64_t n1, n2;
        if (!(step_T(1, &n1) == -1 && n1 == 3 && step_T(3, &n2) == 2 && n2 == 1)) return 1;
        if (!(step_T(5, &n1) == 0 && n1 == 7 && step_T(7, &n2) == 1 && n2 == 5)) return 1;
        if (!(step_T(35, &n1) == 0 && n1 == 47 && step_T(47, &n2) == 1 && n2 == 35)) return 1;
        printf("SELF-TEST PASS: direct=3 ({1,3},{5,7},{35,47}), bottleneck=2 ({5,7},{35,47}), exact tuples verified, planted-miss caught (%d!=3)\n", h_planted);
        free(spf);
        return 0;
    }

    uint64_t direct_limit = 50000000ULL;
    uint64_t pp_limit = 2000000000ULL;
    struct timespec t0, t1, t2, t3;

    clock_gettime(CLOCK_MONOTONIC, &t0);
    build_spf(pp_limit);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt_sieve = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    printf("SIEVE_DONE max_n=%llu time=%.3fs\n", (unsigned long long)pp_limit, dt_sieve);
    fflush(stdout);

    int h_direct = run_direct(direct_limit, 0);
    clock_gettime(CLOCK_MONOTONIC, &t2);
    double dt_direct = (t2.tv_sec - t1.tv_sec) + 1e-9 * (t2.tv_nsec - t1.tv_nsec);
    printf("DIRECT_DONE odd_u_le=%llu hits=%d time=%.3fs\n",
           (unsigned long long)direct_limit, h_direct, dt_direct);
    fflush(stdout);

    uint64_t pp_tested = 0;
    int h_bn = run_bottleneck(pp_limit, &pp_tested);
    clock_gettime(CLOCK_MONOTONIC, &t3);
    double dt_bn = (t3.tv_sec - t2.tv_sec) + 1e-9 * (t3.tv_nsec - t2.tv_nsec);
    printf("BOTTLENECK_DONE pe_le=%llu pp_tested=%llu hits=%d time=%.3fs\n",
           (unsigned long long)pp_limit, (unsigned long long)pp_tested, h_bn, dt_bn);
    fflush(stdout);

    if (h_direct != 3 || h_bn != 2) {
        printf("NEW_CYCLE_DETECTED! direct=%d bottleneck=%d\n", h_direct, h_bn);
    } else {
        printf("CERTIFIED_NO_NEW_CYCLES direct_odd_u_le=%llu bottleneck_pe_le=%llu\n",
               (unsigned long long)direct_limit, (unsigned long long)pp_limit);
    }
    free(spf);
    return 0;
}
