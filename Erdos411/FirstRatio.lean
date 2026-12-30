import Erdos411.Drift

namespace Erdos411

open Nat Finset

lemma odd_le_totient_sq {n : ℕ} (hn : Odd n) : n ≤ (φ n)^2 := by
  let P := ∏ q ∈ n.primeFactors, q
  let F := ∏ q ∈ n.primeFactors, (q-1)
  have hp : 0 < P := prod_pos fun _ h => (Nat.mem_primeFactors.mp h).1.pos
  have hpn : P ≤ n := prod_primeFactors_le_self hn.pos
  have hpf : P ≤ F^2 := by
    unfold F
    rw [← Finset.prod_pow]
    apply prod_le_prod
    intro q hq
    have ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
    have hne : q ≠ 2 := fun h => hn.not_two_dvd_nat (h ▸ hd)
    have h3 : 3 ≤ q := by have := hq'.two_le; omega
    zify [show 1 ≤ q by omega]
    nlinarith
  have hmul : φ n * P = n * F := totient_mul_prod_primeFactors hn.pos
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
  calc
    _ = n * P * P := by ring
    _ ≤ n * n * F^2 := Nat.mul_le_mul (Nat.mul_le_mul_left n hpn) hpf
    _ = (n*F)^2 := by ring
    _ = (φ n)^2 * P^2 := by rw [← hmul, mul_pow]

namespace RisingArc

variable {u : ℕ → ℕ} {s p e : ℕ} (h : RisingArc u s p e)
include h

lemma second_step (hs : 2 ≤ s) : 2 * p^(e-1) < 3 * φ (u 1) := by
  have he := h.exponent
  by_cases he1 : e = 1
  · have := Nat.totient_pos.mpr (h.odd 1).pos
    simp only [he1, Nat.sub_self, pow_zero, mul_one]
    omega
  have h2 : 2 ≤ e := by omega
  obtain ⟨A,hA⟩ := h.survives (by omega : 1 ≤ s) (by omega : e-2+1 < e)
  have ho : Odd A := by
    have hno := (h.odd 1).not_two_dvd_nat
    rw [hA] at hno
    have hnd : ¬ 2 ∣ A := fun hd => hno (dvd_mul_of_dvd_right hd _)
    rw [Nat.odd_iff]
    omega
  have hp : 7 ≤ p := by have := h.residue; omega
  have hpow : p^(e-1) = p^(e-2)*p := by
    rw [← pow_succ, show e-2+1 = e-1 by omega]
  have hlow : p*(3*p-1) < 4*A := by
    apply Nat.lt_of_mul_lt_mul_left (a := p^(e-2))
    rw [← mul_assoc, ← hpow, ← h.start, mul_left_comm _ 4, ← hA]
    exact Nat.mul_lt_mul_of_pos_left (h.increasing 0 (by omega)) (by decide)
  have hsquare := odd_le_totient_sq ho
  have hf : 4*p < 5*φ A := by
    by_contra! hle
    have := Nat.mul_le_mul hle hle
    rw [Nat.mul_sub, mul_one] at hlow
    have heq : p*(3*p)-p+p = p*(3*p) := Nat.sub_add_cancel (by nlinarith)
    nlinarith
  have hcmp : 2*p*p < 3*(p-1)*φ A := by
    have hp6 : 6*p ≤ 7*(p-1) := by omega
    have := Nat.mul_le_mul hp6 hf.le
    nlinarith
  have hb := totient_mul_prime_pow_ge h.prime (e-2) A
  rw [hA,hpow]
  apply Nat.lt_of_mul_lt_mul_left (a := p)
  linarith [Nat.mul_lt_mul_of_pos_left hcmp (pow_pos h.prime.pos (e-2))]

/-- The product formula alone misses 2/3. The second summand supplies the strict slack. -/
theorem first_ratio (hs : 2 ≤ s) : 3 * φ (u 0) < 2 * u 0 := by
  have hle : φ (u 0) + φ (u 1) ≤ ∑ i ∈ range s, φ (u i) := by
    have hsub := sum_le_sum_of_subset_of_nonneg (range_mono hs)
      (f := fun i => φ (u i)) (fun i _ _ => Nat.zero_le _)
    simpa [sum_range_succ] using hsub
  have hp := h.prime.two_le
  have heq : 4*u 0 + p^(e-1) = p^(e-1)*(3*p) := by
    rw [h.start, ← mul_add_one, Nat.sub_add_cancel (by omega)]
  linarith [h.total, h.second_step hs]

end RisingArc
/-- A strict ratio and the congruence on p do not force 11 to occur. -/
theorem missing_eleven : Nat.Prime 607 ∧ 607 % 8 = 7 ∧ 4*455+1 = 3*607 ∧
    ¬ 3 ∣ 455 ∧ ¬ 11 ∣ 455 ∧ 3*φ 455 < 2*455 := by
  have f : φ 455 = 288 := by
    change φ (5*(7*13)) = 288
    rw [Nat.totient_mul (by decide : Nat.Coprime 5 (7*13)),
        Nat.totient_mul (by decide : Nat.Coprime 7 13),
        Nat.totient_prime (by decide : Nat.Prime 5),
        Nat.totient_prime (by decide : Nat.Prime 7),
        Nat.totient_prime (by decide : Nat.Prime 13)]
  rw [f]
  norm_num

end Erdos411
