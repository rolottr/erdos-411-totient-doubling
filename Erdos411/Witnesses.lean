import Erdos411.Main

/-!
# Non-Vacuity Witnesses and Small-Value Sanity Checks for `Erdos411`

Small-value sanity checks and non-vacuity witnesses for `Erdos411.Main` (`g n = n + φ n`),
including a direct numerical primorial inequality check at `385`; no higher-period (`r ≥ 3`)
solution is exhibited.
-/

namespace Erdos411.Witnesses

open Filter Nat Erdos411

-- 0. Definitional equality against upstream_411.lean definitions (`g n = n + φ n` and target set)
theorem g_defeq_upstream (n : ℕ) : g n = n + φ n := rfl

theorem isEventualDoubling_defeq_upstream (p : ℕ × ℕ) :
    IsEventualDoubling p.1 p.2 =
      (0 < p.1 ∧ 0 < p.2 ∧ ∀ᶠ k in atTop, g^[k + p.2] p.1 = 2 * g^[k] p.1) := rfl

-- 1. Small-value sanity checks of `g` matching hand calculations and `upstream_411.lean`
theorem g_small_values :
    g 1 = 2 ∧ g 2 = 3 ∧ g 3 = 5 ∧ g 4 = 6 ∧ g 6 = 8 ∧
    g 10 = 14 ∧ g 14 = 20 ∧ g 18 = 24 ∧ g 24 = 32 ∧
    g 70 = 94 ∧ g 94 = 140 ∧ g 140 = 188 := by
  decide

-- 2. Odd-part transition sanity checks on {1,3}, {5,7}, {35,47}
theorem odd_part_cycles_sanity :
    T 1 = 3 ∧ T 3 = 1 ∧ T 5 = 7 ∧ T 7 = 5 ∧ T 35 = 47 ∧ T 47 = 35 := by
  refine ⟨T_one, T_three, ?_, ?_, ?_, ?_⟩
  · have h : stepNum 5 = 2 ^ 1 * 7 := by decide
    unfold T; rw [h, oddPart_two_pow_mul (by decide)]
  · have h : stepNum 7 = 2 ^ 2 * 5 := by decide
    unfold T; rw [h, oddPart_two_pow_mul (by decide)]
  · have h : stepNum 35 = 2 ^ 1 * 47 := by decide
    unfold T; rw [h, oddPart_two_pow_mul (by decide)]
  · have h : stepNum 47 = 2 ^ 2 * 35 := by decide
    unfold T; rw [h, oddPart_two_pow_mul (by decide)]

-- 3. Non-vacuity of `IsEventualDoubling n 2` matching upstream `ten`, `ninety_four`, `eighteen`
theorem witness_ten : IsEventualDoubling 10 2 :=
  cambie_family_is_solution ⟨0, 1, le_rfl, 5, by simp, by decide⟩

theorem witness_ninety_four : IsEventualDoubling 94 2 :=
  cambie_family_is_solution ⟨0, 1, le_rfl, 47, by simp, by decide⟩

theorem witness_eighteen_transient : IsEventualDoubling 18 2 :=
  transient_two_pow_three_pow_solution (a := 1) (b := 2) (by decide) (Or.inr (by decide))

theorem witness_four : IsEventualDoubling 4 2 :=
  cambie_family_is_solution ⟨0, 1, le_rfl, 2, by simp, by decide⟩

-- 4. Non-vacuity of `erdos_411_r2_iff_cambie_of_card_le_four` (both hypotheses simultaneously satisfied!)
theorem witness_r2_card_le_four_ten :
    IsEventualDoubling 10 2 ∧
      ∀ᶠ k in atTop, (oddPart (g^[k] 10)).primeFactors.card ≤ 4 := by
  refine ⟨witness_ten, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨0, fun k hk => ?_⟩
  clear hk
  have h10 : oddPart (g^[k] 10) = 5 ∨ oddPart (g^[k] 10) = 7 := by
    have hT := oddPart_iterate_eq_T_iterate (n := 10) (by decide) (by decide) k
    have ho10 : oddPart 10 = 5 := by
      have : (10 : ℕ) = 2 ^ 1 * 5 := by norm_num
      rw [this, oddPart_two_pow_mul (by decide)]
    rw [hT, ho10]
    clear hT
    induction k with
    | zero => left; rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h5 | h7
      · right; rw [h5]; exact odd_part_cycles_sanity.2.2.1
      · left; rw [h7]; exact odd_part_cycles_sanity.2.2.2.1
  rcases h10 with h5 | h7
  · rw [h5, (by decide : Nat.Prime 5).primeFactors]; decide
  · rw [h7, (by decide : Nat.Prime 7).primeFactors]; decide

-- 5. Non-vacuity of `odd_r2_eq_card_le_four` on M = 5, 35, 1295 (and 1679615)
theorem witness_odd_r2_solutions :
    (Odd 5 ∧ 3 * Nat.totient 5 = 2 * (5 + 1)) ∧
    (Odd 35 ∧ 3 * Nat.totient 35 = 2 * (35 + 1)) ∧
    (Odd 1295 ∧ 3 * Nat.totient 1295 = 2 * (1295 + 1)) ∧
    (Odd 1679615 ∧ 3 * Nat.totient 1679615 = 2 * (1679615 + 1)) := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · have h1295 : (1295 : ℕ) = 5 * 7 * 37 := by norm_num
    have hphi : Nat.totient 1295 = 864 := by
      rw [h1295, Nat.totient_mul (by decide), Nat.totient_mul (by decide)]
      decide
    omega
  · have hM : (1679615 : ℕ) = 5 * 7 * 37 * 1297 := by norm_num
    have hphi : Nat.totient 1679615 = 1119744 := by
      rw [hM, Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_mul (by decide)]
      have h5 : Nat.totient 5 = 4 := by decide
      have h7 : Nat.totient 7 = 6 := by decide
      have h37 : Nat.totient 37 = 36 := by decide
      have h1297p : Nat.Prime 1297 := by norm_num
      have h1297 : Nat.totient 1297 = 1296 := Nat.totient_prime h1297p
      rw [h5, h7, h37, h1297]
    omega

-- 6. Non-vacuity of `no_solution_of_odd_or_le_two` and `no_solution_r_eq_one`
theorem witness_odd_and_r1_impossibility :
    (¬ ∀ᶠ k in atTop, g^[k + 2] 1 = 2 * g^[k] 1) ∧
    (¬ ∀ᶠ k in atTop, g^[k + 2] 2 = 2 * g^[k] 2) ∧
    (¬ ∀ᶠ k in atTop, g^[k + 2] 3 = 2 * g^[k] 3) ∧
    (¬ ∀ᶠ k in atTop, g^[k + 1] 10 = 2 * g^[k] 10) :=
  ⟨no_solution_of_odd_or_le_two 1 2 (by decide) (by decide) (Or.inr (by decide)),
   no_solution_of_odd_or_le_two 2 2 (by decide) (by decide) (Or.inr (by decide)),
   no_solution_of_odd_or_le_two 3 2 (by decide) (by decide) (Or.inl (by decide)),
   no_solution_r_eq_one 10 (by decide)⟩

-- 7. Non-vacuity of `totient_mul_prod_primeFactors` and `primorial_totient_lower_bound` on n = 385
theorem witness_primorial_bound_385 :
    (4 * 6 * 10 : ℕ) * 385 ≤ (5 * 7 * 11 : ℕ) * Nat.totient 385 := by
  have h385 : (385 : ℕ) = 5 * 7 * 11 := by norm_num
  have hphi : Nat.totient 385 = 240 := by
    rw [h385, Nat.totient_mul (by decide), Nat.totient_mul (by decide)]
    decide
  omega

end Erdos411.Witnesses
