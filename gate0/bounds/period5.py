"""Recheck the period-five product bound, using the same split at 37 as for r = 3, 4."""
from functools import lru_cache
from itertools import product

from verify import (SCALE, Y_SPLIT, chain_free_subsets, check_product_exceeds_rhs,
                    need, primorial_lower_exact, sieve_primes)

E = 650_000


def chain_lower(primes, exponent, length, has_three):
    small = [q for q in primes if 3 <= q <= Y_SPLIT]
    groups = {}
    for support, banned in chain_free_subsets(small, length):
        if (3 in support) != has_three:
            continue
        ratio = SCALE
        for q in support:
            ratio = ratio * (q - 1) // q
        groups[banned] = min(ratio, groups.get(banned, SCALE))
    need(groups, "empty support family")

    # Give the primes above 37 the full size allowance, ignoring the cost
    # of the small support. For a cheap first bound, impose bans only through
    # 50,000 and give the primes beyond that cutoff their own full allowance.
    cutoff = 50_000
    middle = [q for q in primes if Y_SPLIT < q <= cutoff]
    tail, _, _ = primorial_lower_exact((q for q in primes if q > cutoff), exponent)
    best = SCALE
    for banned, ratio in sorted(groups.items(), key=lambda pair: pair[1]):
        crude = ratio
        for q in middle:
            if all((q - 1) % b for b in banned):
                crude = crude * (q - 1) // q
        if crude * tail // SCALE >= best:
            continue
        allowed = (q for q in primes if q > Y_SPLIT and all((q - 1) % b for b in banned))
        lower, _, _ = primorial_lower_exact(allowed, exponent)
        best = min(best, ratio * lower // SCALE)
    return best


def main():
    primes, _ = sieve_primes(24_000_000)

    @lru_cache(None)
    def bound(i, current, following):
        exponent = E * (i + 1)
        if i == 3 or (i == 2 and not current and not following):
            return chain_lower(primes, exponent, 4 - i, current)
        allowed = (q for q in primes if q >= 3 and (current or q != 3)
                   and (current == following or q % 3 != 1))
        return primorial_lower_exact(allowed, exponent)[0]

    for bits in product([False, True], repeat=3):
        states = (False, *bits, False)
        label = ''.join('Y' if b else 'N' for b in bits)
        ratios = [bound(i, states[i], states[i+1]) for i in range(4)]
        value, _, _ = check_product_exceeds_rhs(ratios, 10**8, label)
        print(f"r=5 {label} product bound (rounded) {value:.6f}")
    print(f"PASS r=5 p > 10^{E} (8 states)")


if __name__ == "__main__":
    main()
