# Erdős Problem #411 — Lean 4 Partial Theorems on $g(n) = n + \varphi(n)$ Doubling Cycles

Partial formalization and bounded searches for [Erdős Problem #411](https://www.erdosproblems.com/411), verified in Lean 4 (`v4.34.1`, Mathlib `v4.34.1`) with zero `sorry`, `admit`, `native_decide`, or custom axioms.

**Author:** Nicolas Fernando Martini (`nmartini.dev@gmail.com`)  
**Upstream target:** `google-deepmind/formal-conjectures` — `FormalConjectures/ErdosProblems/411.lean` at commit `e688457d92e4b8e29c5b1d9929df72c01d00191a`  
**Status:** Partial result (general `erdos_411` and unrestricted `erdos_411.variants.cambie` remain open).

## What Is Proved in Lean 4

With $g(n) = n + \varphi(n)$ and `IsEventualDoubling n r := 0 < n ∧ 0 < r ∧ ∀ᶠ k in atTop, g^[k + r] n = 2 * g^[k] n`:

1. **Parity, $r = 1$ Impossibility & Entry Families (`Erdos411.Basic`):** `no_solution_of_odd_or_le_two`, `even_and_ge_four_of_eventual_doubling`, `no_solution_r_eq_one`, unconditional sufficiency of Cambie's family (`cambie_family_is_solution`), and the transient family $2^a \cdot 3^b$ (`transient_two_pow_three_pow_solution`).
2. **Odd-Part Reduction & Universal Prime-Power Bottleneck (`Erdos411.OddPart`):** `g_two_pow_mul_odd`, `valuation_budget_and_product_identity`, `minimal_period_eq_r`, `odd_not_four_dvd_totient_iff`, `stepVal_eq_two_iff`, and `universal_prime_power_bottleneck`: every cycle outside $\{1, 3\}$ reaches a bottleneck odd part $p^e$ ($p \equiv 7 \pmod 8$, $e \ge 1$) with $4 u_0 = p^{e-1}(3p - 1)$ and $4 \mid \varphi(u_i)$ strictly increasing along the remaining steps.
3. **Period-2 Classification Under $\omega(\text{oddPart}) \le 4$ (`Erdos411.PeriodTwo`, `Erdos411.Main`):** `r2_prime_and_cyclic_structure` reduces $r = 2$ outside $\{1, 3\}$ to odd squarefree cyclic solutions of $3\varphi(M) = 2(M + 1)$ with prime $p = (4M + 1)/3$ ($2^l M \to 2^l p \to 2^{l+1} M$). `odd_r2_eq_card_le_four` gives $M \in \{5, 35, 1295, 1679615\}$ (only $5, 35$ have prime partners), yielding `erdos_411_r2_iff_cambie_of_card_le_four`.
4. **Exponent-Independent Higher-Period Bound (`Erdos411.HigherPeriod`):** For **every** $r \ge 3$ and every exponent $e \ge 1$, `higher_period_bottleneck_gt_ten_pow_sixty` proves the cycle's bottleneck prime satisfies $p > 10^{60}$ (via a 3-adic dichotomy on $u_1$ and explicit primorial-totient products), and `higher_period_eventually_gt_ten_pow_sixty` records that the orbit eventually exceeds $10^{60}$. (This is a cycle bottleneck prime bound, not a bound on the initial seed $n$.)
5. **Non-Vacuity Witnesses (`Erdos411.Witnesses`):** `g_defeq_upstream`, `isEventualDoubling_defeq_upstream`, and concrete witnesses including `witness_four`, `witness_ten`, `witness_ninety_four`, `witness_eighteen_transient`, and a direct numerical primorial inequality check at $385$.

## Bounded Computational Searches (`search/`)

- **`search/search_cycles.c` (`logs/search_cycles.log`):**
  - Direct unpruned search for doubling cycles (satisfying the valuation budget) with minimum odd part $\le 5 \times 10^7$: exact hits $\{1, 3\}$, $\{5, 7\}$, $\{35, 47\}$.
  - Bottleneck prime-power search over $24{,}558{,}652$ prime powers $p^e \le 2 \times 10^9$ ($p \equiv 7 \pmod 8$, all $r \ge 2$): exact hits $\{5, 7\}$, $\{35, 47\}$.
- **`search/search_r2_egyptian.c` (`logs/search_r2_egyptian_k1_6.log`):** Unbounded-$M$ cyclic Egyptian-fraction DFS for $\omega(M) \in \{1,\dots,6\}$ (`overflow_skips = 0`, deterministic 15-base Miller–Rabin within 64 bits; CLI capped at `k ≤ 6` and fails closed on any overflow skip): unique solutions $M \in \{5, 35, 1295, 1679615\}$ for $\omega \le 4$ (prime partners for $5, 35$) and zero solutions for $\omega = 5, 6$.

## What Is Not Claimed

- Neither `erdos_411` nor the unrestricted `erdos_411.variants.cambie` equality is proved.
- Period $r = 2$ with $\omega(M) \ge 7$ and periods $r \ge 3$ with bottleneck prime $p > 10^{60}$ remain open.
- `higher_period_bottleneck_gt_ten_pow_sixty` bounds the bottleneck prime in the cycle, not the seed $n$.
- No kernel `--bridge` import against `formal-conjectures` is bundled; statement fidelity was checked by independent blind review.

## Prior Work & Credits

- P. Erdős & R. L. Graham (1980) for Problem #411.
- S. Cambie for the period-2 entry conjecture.
- [OEIS A383044](https://oeis.org/A383044) for solutions to $3\varphi(M) = 2(M + 1)$.
- S. Steinerberger (`arXiv:2504.08023`, §2.1) and Hercher (as noted in the upstream dossier) for related analysis of iterated $n + \varphi(n)$ doubling orbits.
- Prior community work on transient families and period-2 bridges (e.g. Wilder). We make no first-discovery claim; our contribution is the unified Lean 4 formalization and bounded verification scripts.

## Verification

```bash
bash verify.sh
```

`verify.sh` runs `scripts/lean_gate.py` (source scan, `lake build Erdos411.Main Erdos411.Witnesses`, `lake-manifest.json` pin check, `leanchecker` replay of all 6 modules, and out-of-band axiom audit on all 36 listed theorems including `witness_four`) followed by `checks/411_check.py --self-test` and `checks/411_check.py`.

Licensed under Apache-2.0 (`LICENSE`). See `NOTICE` and `CITATION.cff`.
