import Erdos411.Main

namespace Erdos411

open Nat Finset

/-- Count a second factor of two at every prime congruent to 1 modulo 4. -/
def weight (m : ℕ) :=
  m.primeFactors.card + (m.primeFactors.filter (fun q => q % 4 = 1)).card

theorem dyadic_weight {m : ℕ} (hm : Odd m) (hs : Squarefree m) :
    2 ^ weight m ∣ φ m := by
  rw [squarefree_totient_eq_prod hm.pos hs, weight, pow_add, ← prod_const, ← prod_const,
    prod_filter, ← prod_mul_distrib]
  refine prod_dvd_prod_of_dvd _ _ fun q hq => ?_
  have ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
  have hn : q ≠ 2 := by
    intro he
    rw [he] at hd
    exact hm.not_two_dvd_nat hd
  have := hp.odd_of_ne_two hn
  rw [Nat.odd_iff] at this
  split_ifs <;> omega

theorem dyadic_cascade {m p : ℕ} (hm : Odd m) (he : 3 * φ m = 2 * (m + 1))
    (hp : 4 * m + 1 = 3 * p) :
    Squarefree m ∧ 2 ^ (weight m - 1) ∣ m + 1 ∧ 2 ^ (weight m + 1) ∣ p + 1 := by
  have hs := coprime_totient_imp_squarefree hm.pos (odd_r2_eq_coprime_totient hm he)
  have hd := dyadic_weight hm hs
  refine ⟨hs, ?_, ?_⟩
  · by_cases hw : weight m = 0
    · simp [hw]
    have h := dvd_mul_of_dvd_right hd 3
    rw [he, show weight m = weight m - 1 + 1 by omega, pow_succ'] at h
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h
  · rw [show p + 1 = 2 * φ m by omega, pow_succ']
    exact Nat.mul_dvd_mul_left _ hd

end Erdos411
