import Erdos411.Basic
import Erdos411.OddPart
import Erdos411.PeriodTwo
import Erdos411.HigherPeriod

/-!
# Erdős Problem #411 — Main Verified Package

Matches the exact definition `def g (n : ℕ) : ℕ := n + Nat.totient n` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/411.lean`,
commit `e688457d92e4b8e29c5b1d9929df72c01d00191a`).

## Main Theorems

1. **Parity & Small-Seed Impossibility (`no_solution_of_odd_or_le_two`, `even_and_ge_four_of_eventual_doubling`)**:
   Every eventual doubling solution `(n, r)` (`n > 0, r > 0`) starts at an even `n ≥ 4`;
   every odd `n` and `n ∈ {1, 2}` eventually stays odd forever and fails for all `r > 0`.
2. **Global `r = 1` Impossibility (`no_solution_r_eq_one`)**:
   For all `n > 0`, `¬ ∀ᶠ k in atTop, g^[k + 1] n = 2 * g^[k] n`.
3. **Known Families & Transient `2^a * 3^b` Family (`cambie_family_is_solution`, `transient_two_pow_three_pow_solution`)**:
   Sufficiency direction of Cambie's conjecture plus the explicit transient family `2^a * 3^b`.
4. **Odd-Part Reduction, Valuation Budget & Minimal Period (`valuation_budget_and_product_identity`, `minimal_period_eq_r`)**:
   Every solution projects to a periodic `T`-orbit of exact minimal period `r`, satisfying
   `∑_{i<r} stepVal u_i = r + 1` and `∏_{i<r} (2 u_i + φ u_i) = 2^(r+1) ∏_{i<r} u_i`.
5. **Universal Prime-Power Bottleneck (`universal_prime_power_bottleneck`)**:
   For arbitrary `r ≥ 1`, every solution either has `r = 2` and enters `{1, 3}`, OR has `r ≥ 2`
   and contains a unique drop step `u_{r-1} = p ^ e` (`p ≡ 7 mod 8` prime, `e ≥ 1`), with
   `4 * u_0 = p^(e-1) * (3p - 1)`, `3 ∤ u_0`, and `r - 1` strictly increasing `4 ∣ φ(u_i)` steps.
6. **Complete `r = 2` Prime/Cyclic Structure & `ω ≤ 4` Classification (`r2_prime_and_cyclic_structure`, `odd_r2_eq_card_le_four`, `r2_classification_primeFactors_le_four`, `r2_classification_prime_powers_and_semiprimes`)**:
   Every `r = 2` cycle outside `{1, 3}` has `e = 1` (prime `p ≡ 7 mod 8`), `4M + 1 = 3p`,
   `3 φ(M) = 2(M + 1)`, and `M` is cyclic (`Nat.Coprime M (φ M)`) and squarefree;
   moreover, for `ω(M) ≤ 4` the only odd solutions to `3 φ(M) = 2(M + 1)` are
   `M ∈ {5, 35, 1295, 1679615}`, where `1295` (`p = 1727 = 11 * 157`) and `1679615`
   (`p = 2239487 = 23 * 97369`) fail primality. Thus Cambie's conjecture holds for all `r = 2`
   solutions with eventual `ω(oddPart) ≤ 4` (including all primes, prime powers, and semiprimes).
7. **Unconditional `r ≥ 3` Lower Bound (`higher_period_bottleneck_gt_ten_pow_sixty`, `higher_period_eventually_gt_ten_pow_sixty`)**:
   (Note: under Cambie's conjecture no `r ≥ 3` solutions exist, so these theorems bound any
   hypothetical counterexample.) For every `r ≥ 3` solution, the bottleneck prime satisfies
   `10 ^ 60 < p` (independently of the exponent `e ≥ 1`!), and eventually `10 ^ 60 < g^[k] n`.
-/

namespace Erdos411

open Filter Nat

/-- Combined `r = 2` necessity + sufficiency characterization under `ω(oddPart) ≤ 4`:
an orbit with eventual `ω(oddPart) ≤ 4` is an `r = 2` eventual doubling solution iff it enters
Cambie's family `{2, 3, 5, 7, 35, 47}`. -/
theorem erdos_411_r2_iff_cambie_of_card_le_four {n : ℕ}
    (hcard : ∀ᶠ k in atTop, (oddPart (g^[k] n)).primeFactors.card ≤ 4) :
    IsEventualDoubling n 2 ↔
      ∃ j l, 1 ≤ l ∧ ∃ q ∈ ({2, 3, 5, 7, 35, 47} : Finset ℕ), g^[j] n = 2 ^ l * q :=
  ⟨fun h => r2_classification_primeFactors_le_four h hcard, cambie_family_is_solution⟩

end Erdos411
