import Erdos411.Classification
import Erdos411.Chains
import Erdos411.Cascade

namespace Erdos411

open Filter Nat

/-- Text of the target equality, using the local g from Basic. -/
def Cambie : Prop :=
  {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ ∀ᶠ k in atTop, g^[k + p.2] p.1 = 2 * g^[k] p.1} =
      {p : ℕ × ℕ | p.2 = 2 ∧ ∃ j l, 1 ≤ l ∧
        ∃ q ∈ ({2, 3, 5, 7, 35, 47} : Finset ℕ), g^[j] p.1 = 2 ^ l * q}

lemma cambie_iff : Cambie ↔ ∀ n r, IsEventualDoubling n r ↔ r = 2 ∧ Enters n := by
  constructor
  · intro h n r
    exact Set.ext_iff.mp h (n,r)
  · intro h
    exact Set.ext fun p => h p.1 p.2

private lemma twice {x : ℕ} (h : Odd x) : g (2*x) = stepNum x := by
  have hc := Nat.prime_two.coprime_iff_not_dvd.mpr h.not_two_dvd_nat
  simp [g, stepNum, Nat.totient_mul hc, Nat.totient_prime Nat.prime_two]

namespace RisingArc

variable {u : ℕ → ℕ} {s p e : ℕ} (h : RisingArc u s p e)
include h

lemma run {i : ℕ} (hi : i ≤ s) : g^[i] (2*u 0) = 2*u i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), twice (h.odd i), stepNum, ← h.step i hi]

lemma start_ge : 4 ≤ 2*u 0 := by
  have := Nat.mul_le_mul_right (3*p-1) (show 1 ≤ p ^ (e-1) from Nat.one_le_pow _ _ h.prime.pos)
  rw [one_mul, ← h.start] at this
  have := h.residue
  omega

theorem doubles (k : ℕ) : g^[k+(s+1)] (2*u 0) = 2 * g^[k] (2*u 0) := by
  induction k with
  | zero =>
    rw [zero_add, Function.iterate_succ_apply', h.run le_rfl, twice (h.odd s), h.last,
      stepNum_prime_pow h.prime h.exponent, ← h.start, Function.iterate_zero_apply]
    ring
  | succ k ih =>
    have hd := (iterate_even_ge_four h.start_ge (even_two_mul _) k).1.two_dvd
    rw [Nat.succ_add, Function.iterate_succ_apply', ih, g_two_mul hd,
      Function.iterate_succ_apply' (n := k)]

theorem solution : IsEventualDoubling (2*u 0) (s+1) :=
  ⟨by have := h.start_ge; omega, Nat.succ_pos _, Eventually.of_forall h.doubles⟩

lemma trace_index (k : ℕ) : ∃ i ≤ s, oddPart (g^[k] (2*u 0)) = u i := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k ≤ s
    · refine ⟨k, hk, ?_⟩
      rw [h.run hk, oddPart_two_mul (h.odd k).pos.ne']
      simpa using (oddPart_two_pow_mul (a := 0) (h.odd k))
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (show s+1 ≤ k by omega)
    obtain ⟨i, hi, he⟩ := ih j (by omega)
    exact ⟨i, hi, by rw [hj, h.doubles, oddPart_two_mul (g_iterate_pos
      (show 0 < 2*u 0 by have := h.start_ge; omega) j).ne', he]⟩

theorem large (hs : 2 ≤ s) : 10^60 < p := by
  obtain ⟨K,q,a,hq,hm,ha,hbig,_,hlast,_⟩ :=
    higher_period_bottleneck_gt_ten_pow_sixty h.solution (by omega)
  obtain ⟨i,hi,hu⟩ := h.trace_index (K+(s+1-1))
  have hiq := hu.symm.trans hlast
  have hge : 3 ≤ u i := by
    have := Nat.pow_le_pow_right hq.pos ha
    rw [pow_one] at this
    omega
  have hdrop := (stepVal_eq_two_iff (h.odd i) hge).mpr ⟨q,a,hq,hm,ha,hiq⟩
  rw [h.unique_drop i hi] at hdrop
  have his : i = s := by split at hdrop <;> omega
  have hd : q ∣ p ^ e := by
    rw [← h.last, ← his, hiq]
    exact dvd_pow_self q (by omega)
  exact (Nat.prime_dvd_prime_iff_eq hq h.prime |>.mp (hq.dvd_of_dvd_pow hd)) ▸ hbig

end RisingArc

lemma Obstruction.counterexample {m p : ℕ} (h : Obstruction m p) :
    IsEventualDoubling (2*m) 2 ∧ ¬ Enters (2*m) := by
  obtain ⟨hm,he,h4,hp,h7,_⟩ := h
  have hpo : Odd p := by rw [Nat.odd_iff]; omega
  have hw : 7 ≤ weight m := h7.trans (Nat.le_add_right _ _)
  have hd := (Nat.pow_dvd_pow 2 (show 8 ≤ weight m+1 by omega)).trans (dyadic_cascade hm he h4).2.2
  have hlarge := Nat.le_of_dvd (Nat.succ_pos _) hd
  norm_num at hlarge
  have h1 : g (2*m) = 2*p := by rw [twice hm, stepNum]; omega
  have h2 : g (g (2*m)) = 2*(2*m) := by
    rw [h1, twice hpo, stepNum, Nat.totient_prime hp]
    omega
  have hsteps := iterate_add_two_eq (by omega : 2 < 2*m) (dvd_mul_right _ _) h2
  refine ⟨⟨by omega, by decide, Eventually.of_forall (fun k => (hsteps k).1)⟩, ?_⟩
  rintro ⟨j,l,hl,q,hq,hj⟩
  have small : oddPart (g^[j] (2*m)) ≤ 47 := by
    rw [hj]
    fin_cases hq
    · rw [← pow_succ, ← mul_one (2^(l+1)), oddPart_two_pow_mul (by decide : Odd 1)]
      decide
    all_goals rw [oddPart_two_pow_mul (by decide)] <;> decide
  have big (k : ℕ) : 47 < oddPart (g^[k] (2*m)) := by
    induction k using Nat.twoStepInduction with
    | zero =>
      rw [Function.iterate_zero_apply, show 2*m = 2^1*m by simp, oddPart_two_pow_mul hm]
      omega
    | one =>
      rw [Function.iterate_one, h1, show 2*p = 2^1*p by simp, oddPart_two_pow_mul hpo]
      omega
    | more k ih _ =>
      rw [(hsteps k).1, oddPart_two_mul (g_iterate_pos (by omega : 0 < 2*m) k).ne']
      exact ih
  exact (big j).not_ge small

/-- Exact reduction. Neither of the two residual nonexistence claims is assumed proved. -/
theorem cambie_reduction : Cambie ↔
    (∀ m p, ¬ Obstruction m p) ∧
    (∀ u s p e, 2 ≤ s → e ≤ s → 10^60 < p → ¬ RisingArc u s p e) := by
  rw [cambie_iff]
  constructor
  · intro hc
    constructor
    · intro m p hm
      exact hm.counterexample.2 ((hc _ _).mp hm.counterexample.1).2
    · intro u s p e hs _ _ arc
      have := ((hc _ _).mp arc.solution).1
      omega
  · rintro ⟨ha,hb⟩ n r
    constructor
    · intro h
      by_cases hr : r = 2
      · subst r
        refine ⟨rfl, ?_⟩
        rcases period_two_alternative h with he | ⟨m,p,hm,_⟩
        · exact he
        exact (ha m p hm).elim
      rcases exact_bottleneck h with ⟨he,_⟩ | ⟨K,p,e,arc,he,_⟩
      · contradiction
      have := arc.exponent
      have hs : 2 ≤ r-1 := by omega
      exact (hb _ _ _ _ hs arc.exponent_bound (arc.large hs) arc).elim
    · rintro ⟨rfl,h⟩
      exact cambie_family_is_solution h

end Erdos411
