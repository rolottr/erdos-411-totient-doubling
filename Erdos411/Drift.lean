import Erdos411.Main

namespace Erdos411

open Nat Finset

/-- A rising arc starts just after the unique drop. Its endpoint is the next drop. -/
structure RisingArc (u : ℕ → ℕ) (s p e : ℕ) : Prop where
  prime : p.Prime
  residue : p % 8 = 7
  exponent : 1 ≤ e
  start : 4 * u 0 = p ^ (e - 1) * (3 * p - 1)
  last : u s = p ^ e
  odd : ∀ i, Odd (u i)
  regular : ∀ i < s, 4 ∣ φ (u i)
  step : ∀ i < s, 2 * u (i+1) = 2 * u i + φ (u i)
  increasing : ∀ i < s, u i < u (i+1)

namespace RisingArc

variable {u : ℕ → ℕ} {s p e : ℕ} (h : RisingArc u s p e)
include h

theorem total : 2 * ∑ i ∈ range s, φ (u i) = p ^ (e-1) * (p+1) := by
  have aux : ∀ j ≤ s, 2 * u 0 + ∑ i ∈ range j, φ (u i) = 2 * u j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [sum_range_succ, ← add_assoc, ih (by omega), h.step j hj]
  have hs := aux s le_rfl
  have he := h.exponent
  have hp := h.prime.two_le
  have pe : p ^ e = p ^ (e-1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel he]
  rw [h.last, pe] at hs
  have eq := h.start
  rw [Nat.mul_sub, mul_one, ← mul_assoc, mul_comm _ 3, mul_assoc] at eq
  have := Nat.le_mul_of_pos_right (p ^ (e-1)) h.prime.pos
  rw [mul_add, mul_one]
  omega

/-- Every divisor of p-1 larger than 2 misses at least one rising totient. -/
theorem avoids {d : ℕ} (hd : d ∣ p-1) (hd2 : 2 < d) :
    ∃ i < s, ¬ d ∣ φ (u i) := by
  by_contra! hall
  have hdS : d ∣ ∑ i ∈ range s, φ (u i) :=
    Finset.dvd_sum fun i hi => hall i (mem_range.mp hi)
  have he := dvd_mul_of_dvd_right hdS 2
  rw [h.total] at he
  have hm : 1 ≡ p [MOD d] := (Nat.modEq_iff_dvd' h.prime.one_le).mpr hd
  have hm' := (hm.pow (e-1)).mul (hm.add (Nat.ModEq.refl 1))
  simp only [one_pow, one_mul] at hm'
  have hzero : 0 ≡ p ^ (e-1) * (p+1) [MOD d] := by
    rw [Nat.modEq_iff_dvd' (Nat.zero_le _), Nat.sub_zero]
    exact he
  have heq : 0 ≡ 2 [MOD d] := hzero.trans hm'.symm
  have := (Nat.modEq_iff_dvd' (by decide : 0 ≤ 2)).mp heq
  have := Nat.le_of_dvd (by decide : 0 < 2 - 0) this
  omega

/-- An odd prime power loses at most one copy of its prime at each regular step. -/
theorem survives {i k : ℕ} (hi : i ≤ s) (hk : k + i < e) : p ^ k ∣ u i := by
  have hc : p.Coprime 2 := h.prime.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := h.residue
    omega
  induction i generalizing k with
  | zero =>
    apply ((hc.pow_right 2).pow_left k).dvd_of_dvd_mul_left
    change p ^ k ∣ 4 * u 0
    rw [h.start]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) _
  | succ i ih =>
    have prev := ih (k := k+1) (by omega) (by omega)
    have hphi := Nat.totient_dvd_of_dvd prev
    rw [Nat.totient_prime_pow_succ h.prime] at hphi
    apply (hc.pow_left k).dvd_of_dvd_mul_left
    rw [h.step i hi]
    exact dvd_add (dvd_mul_of_dvd_right ((Nat.pow_dvd_pow p (by omega : k ≤ k+1)).trans prev) _)
      ((dvd_mul_right _ _).trans hphi)

theorem late_avoidance {d : ℕ} (hd : d ∣ p-1) (hd2 : 2 < d) :
    ∃ i < s, e ≤ i+1 ∧ ¬ p ∣ u i ∧ ¬ d ∣ φ (u i) := by
  obtain ⟨i, hi, hnd⟩ := h.avoids hd hd2
  have hn : ¬ p ∣ u i := fun hp => hnd (hd.trans (prime_dvd_imp_pred_dvd_totient h.prime hp))
  refine ⟨i, hi, ?_, hn, hnd⟩
  by_contra! he
  exact hn (by simpa using h.survives hi.le (by omega : 1+i < e))

theorem exponent_bound : e ≤ s := by
  have := h.residue
  obtain ⟨i, hi, hei, _⟩ := h.late_avoidance (dvd_refl (p-1)) (by omega)
  omega

theorem product :
    (∏ i ∈ range s, (1 + (φ (u i) : ℚ) / (2 * u i))) = 4 * (p : ℚ) / (3 * p - 1) := by
  have pos (i : ℕ) : 0 < (u i : ℚ) := by
    have : 0 < u i := (h.odd i).pos
    exact_mod_cast this
  have aux : ∀ j ≤ s, (∏ i ∈ range j, (1 + (φ (u i) : ℚ) / (2 * u i))) *
      (u 0 : ℚ) = u j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [prod_range_succ, mul_right_comm, ih (by omega)]
      have hs : 2 * (u (j+1) : ℚ) = 2 * u j + φ (u j) := by exact_mod_cast h.step j hj
      have := pos j
      field_simp
      linarith
  have hp := h.prime.two_le
  have start : 4 * (u 0 : ℚ) = (p : ℚ) ^ (e-1) * (3 * p - 1) := by
    have ht := congrArg (fun x : ℕ => (x : ℚ)) h.start
    push_cast [Nat.cast_sub (by omega : 1 ≤ 3 * p)] at ht
    exact ht
  have hlast := aux s le_rfl
  rw [h.last, Nat.cast_pow] at hlast
  have pe : (p : ℚ) ^ e = (p : ℚ) ^ (e-1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel h.exponent]
  rw [pe] at hlast
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  apply (eq_div_iff (by linarith : 3 * (p : ℚ) - 1 ≠ 0)).mpr
  apply mul_left_cancel₀ (by positivity : (p : ℚ) ^ (e-1) ≠ 0)
  rw [mul_left_comm, ← start]
  linarith

theorem tight_gcd (tight : e = s) :
    Nat.gcd (p-1) (φ (u (s-1))) = 2 := by
  have he := h.exponent
  have hm := h.residue
  have h4 := h.regular (s-1) (by omega)
  have hlo : 2 ∣ Nat.gcd (p-1) (φ (u (s-1))) := Nat.dvd_gcd (by omega) (by omega)
  by_contra hn
  have pos := Nat.gcd_pos_of_pos_left (φ (u (s-1))) (by omega : 0 < p-1)
  obtain ⟨i, hi, hei, _, hnd⟩ := h.late_avoidance (Nat.gcd_dvd_left (p-1) (φ (u (s-1)))) (by omega)
  apply hnd
  rw [show i = s-1 by omega]
  exact Nat.gcd_dvd_right _ _

theorem unique_drop :
    ∀ i ≤ s, stepVal (u i) = if i = s then 2 else 1 := by
  intro i hi
  have hp := h.residue
  have hu : 3 ≤ u 0 := by
    have := Nat.mul_le_mul_right (3*p-1) (show 1 ≤ p ^ (e-1) from Nat.one_le_pow _ _ h.prime.pos)
    rw [one_mul, ← h.start] at this
    omega
  have ge : 3 ≤ u i := by
    induction i with
    | zero => exact hu
    | succ i ih => exact le_trans (ih (by omega)) (h.increasing i hi).le
  split_ifs with heq
  · subst i
    exact (stepVal_eq_two_iff (h.odd s) ge).mpr ⟨p,e,h.prime,h.residue,h.exponent,h.last⟩
  · exact (stepVal_eq_one_iff_four_dvd_totient (h.odd i) ge).mpr (h.regular i (by omega))

end RisingArc

theorem exact_bottleneck {n r : ℕ} (h : IsEventualDoubling n r) :
    (r = 2 ∧ ∃ j l, 1 ≤ l ∧ (g^[j] n = 2 ^ l * 2 ∨ g^[j] n = 2 ^ l * 3)) ∨
    (∃ K p e, let u := fun i => oddPart (g^[K+i] n)
              RisingArc u (r-1) p e ∧ e < r ∧ ¬ 3 ∣ u 0 ∧
              (∀ i, u (i+r) = u i) ∧
              (∀ i < r, stepVal (u i) = if i = r-1 then 2 else 1) ∧
              (∏ i ∈ range (r-1), (1 + (φ (u i) : ℚ) / (2 * u i))) =
                4 * (p : ℚ) / (3 * p - 1)) := by
  rcases universal_prime_power_bottleneck h with a |
      ⟨hr, K, p, e, hp, hm, he, _, hl, h0, h3, hs, ht⟩
  · exact Or.inl a
  obtain ⟨hev, hge⟩ := even_and_ge_four_of_eventual_doubling h
  let u := fun i => oddPart (g^[K+i] n)
  have arc : RisingArc u (r-1) p e := by
    refine ⟨hp, hm, he, ?_, hl, ?_, fun i hi => (hs i hi).1,
      fun i hi => (hs i hi).2.1, fun i hi => (hs i hi).2.2⟩
    · simpa [u] using h0
    · intro i
      have := iterate_even_ge_four hge hev (K+i)
      exact odd_oddPart (by omega)
  have := arc.exponent_bound
  exact Or.inr ⟨K, p, e, arc, by omega, h3, fun i => (ht i).2,
    fun i hi => arc.unique_drop i (by omega), arc.product⟩

end Erdos411
