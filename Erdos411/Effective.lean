import Erdos411.Reduction
import Erdos411.Finite
import Erdos411.Period

namespace Erdos411

/-- Only indices through s matter. Hold the endpoint constant afterwards. -/
def path (p e s i : ℕ) : ℕ :=
  (fun x : ℕ => x + x.totient / 2)^[min i s] (p^(e-1) * (3*p-1) / 4)

theorem RisingArc.canonical {u : ℕ → ℕ} {s p e : ℕ} (h : RisingArc u s p e) :
    RisingArc (path p e s) s p e := by
  have eq (i : ℕ) (hi : i ≤ s) : path p e s i = u i := by
    unfold path
    rw [min_eq_left hi]
    induction i with
    | zero =>
      rw [Function.iterate_zero_apply, ← h.start, Nat.mul_div_cancel_left _ (by decide)]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have := h.step i hi
      omega
  refine ⟨h.prime, h.residue, h.exponent, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq 0 (Nat.zero_le _), h.start]
  · rw [eq s le_rfl, h.last]
  · intro i
    have hc : path p e s i = path p e s (min i s) := by simp [path]
    rw [hc, eq _ (min_le_right _ _)]
    exact h.odd _
  · intro i hi
    rw [eq i hi.le]
    exact h.regular i hi
  · intro i hi
    rw [eq (i+1) hi, eq i hi.le]
    exact h.step i hi
  · intro i hi
    rw [eq (i+1) hi, eq i hi.le]
    exact h.increasing i hi

/-- The two remaining unbounded parameters are k (number of primes) and p (drop prime).
For fixed k the partner is uniquely determined by m. For fixed p each arc is deterministic. -/
theorem effective_reduction : Cambie ↔
    (∀ k ≥ 7, ∀ m p : ℕ, m.primeFactors.card = k →
      (3*k+2)*m ≤ (3*k+2)^(2^k) → 3*p = 4*m+1 → ¬ Obstruction m p) ∧
    (∀ p : ℕ, p.Prime → p % 8 = 7 → 10^60 < p →
      ∀ s : ℕ, 2 ≤ s → (s:ℝ)+1 ≤ 15 + 4*Real.log (1 + Real.log p) →
      ∀ e : ℕ, 1 ≤ e → e ≤ s → ¬ RisingArc (path p e s) s p e) := by
  rw [cambie_reduction]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨fun _ _ m p _ _ _ => ha m p,
      fun p _ _ hp s hs _ e _ he => hb _ s p e hs he hp⟩
  · rintro ⟨ha,hb⟩
    constructor
    · intro m p hm
      have hcopy := hm
      obtain ⟨ho,he,h4,_,hk,_⟩ := hcopy
      exact ha m.primeFactors.card hk m p rfl (effective_size ho he le_rfl) h4.symm hm
    · intro u s p e hs he hp arc
      exact hb p arc.prime arc.residue hp s hs arc.period_bound e arc.exponent he arc.canonical

theorem witness_arc : RisingArc (path 7 1 1) 1 7 1 := by
  refine ⟨by decide, by decide, le_rfl, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i = 0
    · subst i
      decide
    unfold path
    rw [min_eq_right (by omega : 1 ≤ i)]
    decide
  all_goals
    intro i hi
    have : i = 0 := by omega
    subst i
    decide

end Erdos411
