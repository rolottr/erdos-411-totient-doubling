import Erdos411.Mean
import Erdos411.Drift
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Erdos411

open Real Finset

/-- An elementary harmonic bound. The parameter Y can be any integer above log(2n). -/
theorem odd_totient_lower {n Y : ℕ} (hn : Odd n) (hY : 0 < Y)
    (hy : log (2*n) ≤ (Y : ℝ)) :
    (n : ℝ) ≤ (6 + 4*log Y) * n.totient := by
  have hn2 := Nat.mul_pos (by decide : 0 < 2) hn.pos
  have hlog := log_natCast_nonneg Y
  have hc : Mean.cost (2*n).primeFactors ≤ log Y + 1 := by
    refine (Mean.cost_bound hn2 hY).trans (add_le_add le_rfl ?_)
    apply (div_le_one (by exact_mod_cast hY : (0:ℝ) < Y)).mpr
    push_cast
    exact hy
  have hm := Mean.mass_bound (fun _ hp => (Nat.mem_primeFactors.mp hp).1)
    (by linarith : 0 < log Y + 1) hc
  have hr := Mean.ratio hn2
  rw [Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.mpr hn.not_two_dvd_nat),
    Nat.totient_prime Nat.prime_two, show 2-1 = 1 by decide, one_mul] at hr
  push_cast at hr
  linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) n.totient)]

namespace RisingArc

variable {u : ℕ → ℕ} {s p e : ℕ} (h : RisingArc u s p e)
include h

lemma size {i : ℕ} (hi : i ≤ s) : u 0 ≤ u i ∧ 2 * u i ≤ p ^ (s+1) := by
  have hmono : ∀ a b, a ≤ b → b ≤ s → u a ≤ u b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih =>
      intro hb
      exact le_trans (ih (by omega)) (h.increasing b hb).le
  refine ⟨hmono 0 i (Nat.zero_le _) hi, ?_⟩
  have hb := hmono i s hi le_rfl
  rw [h.last] at hb
  rw [pow_succ']
  exact Nat.mul_le_mul h.prime.two_le (hb.trans (Nat.pow_le_pow_right h.prime.pos h.exponent_bound))

lemma length_from_ratio {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ i < s, (u i : ℝ) ≤ c * (u i).totient) : 5 * (s:ℝ) ≤ 4 * c := by
  have hsum : (s:ℝ) * u 0 ≤ c * ∑ i ∈ range s, ((u i).totient : ℝ) := by
    rw [mul_sum]
    have hpt : ∀ i ∈ range s, (u 0 : ℝ) ≤ c * (u i).totient := by
      intro i hi
      have hlt := mem_range.mp hi
      exact le_trans (by exact_mod_cast (h.size hlt.le).1 : (u 0 : ℝ) ≤ u i) (hbound i hlt)
    simpa using sum_le_sum hpt
  have hp := h.residue
  have hratio : 5 * ∑ i ∈ range s, (u i).totient ≤ 4 * u 0 := by
    have le := Nat.mul_le_mul_left (p ^ (e-1)) (show 5*(p+1) ≤ 2*(3*p-1) by omega)
    rw [h.start]
    linarith [h.total]
  have lr : 5 * ∑ i ∈ range s, ((u i).totient : ℝ) ≤ 4 * (u 0 : ℝ) := by exact_mod_cast hratio
  apply le_of_mul_le_mul_right _ (by exact_mod_cast (h.odd 0).pos : (0:ℝ) < u 0)
  linarith [mul_le_mul_of_nonneg_left lr hc]

/-- Every period and exponent are effectively bounded in terms of the prime alone. -/
theorem period_bound : (s:ℝ) + 1 ≤ 15 + 4 * log (1 + log p) := by
  have hp : (1:ℝ) < p := by exact_mod_cast h.prime.one_lt
  have hp0 : 0 < log p := log_pos hp
  let Y := (s+1) * ⌈log p⌉₊
  have hceil := Nat.le_ceil (log p)
  have hc : 0 < (⌈log p⌉₊ : ℝ) := hp0.trans_le hceil
  have hY : 0 < Y := Nat.mul_pos (Nat.succ_pos _) (by exact_mod_cast hc)
  have hB := h.length_from_ratio (c := 6 + 4 * log Y) (by have := log_natCast_nonneg Y; positivity)
    (fun i hi => odd_totient_lower (h.odd i) hY (by
      have ht := log_le_log (by have := (h.odd i).pos; positivity : (0:ℝ) < 2*u i)
        (by exact_mod_cast (h.size hi.le).2 : (2:ℝ) * u i ≤ (p:ℝ)^(s+1))
      rw [log_pow] at ht
      unfold Y
      rw [Nat.cast_mul]
      exact ht.trans (mul_le_mul_of_nonneg_left hceil (by positivity))))
  have hlog : log Y ≤ log ((s:ℝ)+1) + log (1+log p) := by
    unfold Y
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, log_mul (by positivity) hc.ne']
    exact add_le_add le_rfl (log_le_log hc (by linarith [Nat.ceil_lt_add_one hp0.le]))
  have h16 : log 16 ≤ 2.8 := by
    rw [show (16:ℝ) = 2^4 by norm_num, log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have ht := log_le_sub_one_of_pos (by positivity : 0 < ((s:ℝ)+1)/16)
  rw [log_div (by positivity) (by positivity)] at ht
  linarith

end RisingArc
end Erdos411
