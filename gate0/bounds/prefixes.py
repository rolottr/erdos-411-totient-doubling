"""Reproduce the domains of the larger searches, stopping with two primes left."""
from bisect import bisect_left, bisect_right
from collections import Counter

from verify import compute_q_max, need, sieve_primes


def prefixes(primes, remaining, chosen=(), m=1, phi=1):
    if remaining == 2:
        yield chosen
        return
    gap = 3 * phi - 2 * m
    lo = max(3 * phi // gap + 1, chosen[-1] + 2 if chosen else 5)
    hi = compute_q_max(m, phi, gap, remaining)
    need(hi <= primes[-1], "prefix sieve too short")
    for q in primes[bisect_left(primes, lo):bisect_right(primes, hi)]:
        if any((q - 1) % t == 0 for t in chosen):
            continue
        if remaining == 6 and chosen == (5, 7) and q < 79 and q not in (53, 59, 73):
            continue
        yield from prefixes(primes, remaining - 1, chosen + (q,), m * q, phi * (q - 1))


def branch(qs):
    if qs[:2] != (5, 7):
        return "outside 35"
    return "q3 >= 79" if qs[2] >= 79 else "q3 in {53,59,73}"


def main():
    primes, _ = sieve_primes(10_000_000)
    seven = sum(1 for _ in prefixes(primes, 7))
    eight = Counter(branch(qs) for qs in prefixes(primes, 8))
    need(seven == 272676, seven)
    need(eight == {"outside 35": 18909, "q3 >= 79": 109661, "q3 in {53,59,73}": 669303}, eight)
    print(f"PASS prefix counts only (two primes left): k=7 {seven}, k=8 {dict(eight)}")


if __name__ == "__main__":
    main()
