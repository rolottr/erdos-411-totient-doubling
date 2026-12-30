import Erdos411.Drift
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace Erdos411.Slow

open Nat Finset

lemma mult (a b : ℕ) : φ (a*b) ≤ a * φ b := by
  induction a using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [mul_assoc, mul_assoc]
    by_cases h : p ∣ a*b
    · rw [totient_mul_of_prime_of_dvd hp h]
      exact Nat.mul_le_mul_left p ih
    rw [totient_mul_of_prime_of_not_dvd hp h]
    exact Nat.mul_le_mul (Nat.sub_le _ _) ih

lemma power {d : ℕ} (hd : 0 < d) (k : ℕ) : φ (d^(k+1)) = d^k * φ d := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.totient_gcd_mul_totient_mul d (d^(k+1))
    rw [Nat.gcd_eq_left (dvd_pow_self _ (by omega)), ih] at h
    apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hd)
    rw [pow_succ' d (k+1), h]
    ring

lemma sparse (L : ℕ) : ∃ d : ℕ, d % 6 = 5 ∧ 5 ∣ d ∧ L * φ d ≤ d := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (6*L))
  have hlog := Real.log_le_log (Real.exp_pos (6*L)) (hN.le.trans
    (by exact_mod_cast Nat.le_succ N : (N:ℝ) ≤ ↑(N+1)))
  rw [Real.log_exp] at hlog
  have hh : (6:ℚ)*L ≤ harmonic N := by
    exact_mod_cast hlog.trans (log_add_one_le_harmonic N)
  let f := fun i : ℕ => 6*i+1
  let d := 5 * ∏ i ∈ range N, f i
  have hmod (k : ℕ) : (∏ i ∈ range k, f i) % 6 = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [prod_range_succ, Nat.mul_mod, ih, show f k % 6 = 1 by unfold f; omega]
  have hd : d % 6 = 5 := by unfold d; rw [Nat.mul_mod, hmod]
  have hd0 : d ≠ 0 := by omega
  have hf (i : ℕ) (hi : i ∈ range N) : f i ∣ d :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem f hi) _
  have sub : (range N).image f ⊆ d.divisors := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨hf i hi, hd0⟩
  have hsum : ∑ i ∈ range N, φ (d / f i) ≤ d := by
    have hu := sum_le_sum_of_subset_of_nonneg sub
      (f := fun x => φ (d / x)) (fun _ _ _ => Nat.zero_le _)
    rw [sum_image (by intro i _ j _ h; unfold f at h; omega),
      Nat.sum_div_divisors d φ, Nat.sum_totient] at hu
    exact hu
  refine ⟨d,hd,dvd_mul_right _ _,?_⟩
  have haux : (6:ℚ)*L * φ d ≤ 6*d := calc
    _ ≤ harmonic N * φ d := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = ∑ i ∈ range N, (↑(i+1) : ℚ)⁻¹ * φ d := by rw [harmonic, sum_mul]
    _ ≤ ∑ i ∈ range N, (6:ℚ)*φ (d / f i) := by
      apply sum_le_sum
      intro i hi
      rw [inv_mul_le_iff₀ (by positivity : 0 < (↑(i+1) : ℚ))]
      have h := mult (f i) (d / f i)
      rw [Nat.mul_div_cancel' (hf i hi)] at h
      rw [← mul_assoc]
      exact_mod_cast h.trans (Nat.mul_le_mul_right _ (show f i ≤ (i+1)*6 by unfold f; omega))
    _ ≤ 6*d := by rw [← mul_sum]; exact_mod_cast Nat.mul_le_mul_left 6 hsum
  have hnat : 6*L * φ d ≤ 6*d := by exact_mod_cast haux
  rw [mul_assoc] at hnat
  omega

lemma primes (s N : ℕ) {d : ℕ} (hd : d % 6 = 5) :
    ∃ p m : ℕ, N < p ∧ p.Prime ∧ p % 8 = 7 ∧ Odd m ∧ 4*m + 1 = 3*p ∧ d^s ∣ m := by
  let b := d^(2*s+1)
  have bd : b % 6 = 5 := by
    unfold b
    rw [pow_succ, pow_mul, Nat.mul_mod, hd, Nat.pow_mod (d^2), Nat.pow_mod d 2, hd]
    norm_num
  let a := (4*b+1)/3
  have heq : 3*a = 4*b+1 := by unfold a; omega
  have ha : a % 8 = 7 := by omega
  have hab : a.Coprime b := by
    have hc : (3*a).Coprime b := by rw [heq,Nat.coprime_mul_right_add_left]; simp
    exact (Nat.coprime_mul_iff_left.mp hc).2
  have h2 : a.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have h8 : a.Coprime (8*b) := Nat.coprime_mul_iff_right.mpr ⟨h2.pow_right 3,hab⟩
  obtain ⟨p,hp,hpr,hpa⟩ := Nat.forall_exists_prime_gt_and_modEq (N+a) (by omega) h8
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (show a ≤ p by omega)).mp hpa.symm
  have hpt : p = a + 8*(b*t) := by rw [← mul_assoc]; omega
  refine ⟨p,b*(1+6*t),by omega,hpr,by omega,?_,?_,?_⟩
  · exact Odd.mul (by rw [Nat.odd_iff]; omega) (by rw [Nat.odd_iff]; omega)
  · rw [hpt]; linarith
  · exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow d (by omega : s ≤ 2*s+1)) _

lemma retain {d L k x : ℕ} (hd : 0 < d) (h5 : 5 ∣ d) (hl : L * φ d ≤ d)
    (hx : d^(k+1) ∣ x) : 4 ∣ φ x ∧ d^k ∣ φ x / 2 ∧ L * φ x ≤ x := by
  have h4 : 4 ∣ φ d := by
    have := Nat.totient_dvd_of_dvd h5
    rwa [Nat.totient_prime (by decide : Nat.Prime 5)] at this
  have hh := Nat.totient_dvd_of_dvd hx
  rw [power hd] at hh
  refine ⟨(dvd_mul_of_dvd_right h4 _).trans hh, ?_, ?_⟩
  · have h2 : 2 ∣ φ d := dvd_trans (by decide : 2 ∣ 4) h4
    have hm : d^k*2 ∣ φ x := (Nat.mul_dvd_mul_left _ h2).trans hh
    exact Nat.dvd_div_of_mul_dvd (by rwa [mul_comm] at hm)
  · obtain ⟨a,ha⟩ := (dvd_pow_self d (by omega : k+1 ≠ 0)).trans hx
    rw [ha, mul_comm d a]
    exact (Nat.mul_le_mul_left L (mult a d)).trans (by rw [mul_left_comm]; gcongr)

def move (x : ℕ) := x + φ x / 2

/-- Arbitrarily slow starts after a prime-power drop. The endpoint condition is absent. -/
theorem undershoot (s e N L : ℕ) (hs : 1 ≤ s) (he : 1 ≤ e) :
    ∃ (p : ℕ) (u : ℕ → ℕ), N < p ∧ p.Prime ∧ p % 8 = 7 ∧
      4*u 0 = p^(e-1)*(3*p-1) ∧
      (∀ i ≤ s, Odd (u i) ∧ 8*u i < 7*p^e) ∧
      (∀ i < s, 4 ∣ φ (u i) ∧ u i < u (i+1) ∧
        2*u (i+1) = 2*u i + φ (u i) ∧ L * φ (u i) ≤ u i) := by
  obtain ⟨d,hd,h5,hsmall⟩ := sparse (4*s+L)
  obtain ⟨p,m,hp,hpr,hpm,ho,hm,hds⟩ := primes s N hd
  let u := fun i => move^[i] (p^(e-1)*m)
  have st : 4*u 0 = p^(e-1)*(3*p-1) := by
    change 4*(p^(e-1)*m) = _
    rw [mul_left_comm, show 3*p-1 = 4*m by omega]
  have lt0 : 4*u 0 < 3*p^e := by
    rw [st, show p^e = p^(e-1)*p by rw [← pow_succ, Nat.sub_add_cancel he], mul_left_comm 3]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hpr.pos _)
  have step (i : ℕ) : u (i+1) = u i + φ (u i) / 2 := Function.iterate_succ_apply' ..
  have inv (i : ℕ) (hi : i ≤ s) :
      Odd (u i) ∧ d^(s-i) ∣ u i ∧ 8*s*u i < (6*s+i)*p^e := by
    induction i with
    | zero =>
      have op : Odd p := by rw [Nat.odd_iff]; omega
      exact ⟨op.pow.mul ho,dvd_mul_of_dvd_right hds _,
        by linarith [Nat.mul_lt_mul_of_pos_left lt0 (by omega : 0 < s)]⟩
    | succ i ih =>
      obtain ⟨hodd,hdiv,hineq⟩ := ih (by omega)
      rw [show s-i = s-(i+1)+1 by omega] at hdiv
      obtain ⟨h4,hpow,hphi⟩ := retain (by omega) h5 hsmall hdiv
      have ux : u i < p^e := by
        apply Nat.lt_of_mul_lt_mul_left (a := 8*s)
        exact hineq.trans_le (Nat.mul_le_mul_right _ (by omega))
      have hh : 8*s*(φ (u i) / 2) ≤ p^e := by
        have hle : 2*(φ (u i)/2) ≤ φ (u i) := by omega
        linarith [Nat.mul_le_mul_left (4*s) hle, Nat.zero_le (L*φ (u i))]
      rw [step]
      refine ⟨by rw [Nat.odd_iff] at *; omega, dvd_add ?_ hpow, by linarith⟩
      exact (Nat.pow_dvd_pow d (by omega : s-(i+1) ≤ s-(i+1)+1)).trans hdiv
  refine ⟨p,u,hp,hpr,hpm,st,?_,?_⟩
  · intro i hi
    obtain ⟨ho',_,hle⟩ := inv i hi
    refine ⟨ho',?_⟩
    apply Nat.lt_of_mul_lt_mul_left (a := s)
    linarith [Nat.mul_le_mul_right (p^e) (show 6*s+i ≤ 7*s by omega)]
  · intro i hi
    obtain ⟨hod,hdiv,_⟩ := inv i hi.le
    rw [show s-i = s-(i+1)+1 by omega] at hdiv
    obtain ⟨h4,_,hphi⟩ := retain (by omega) h5 hsmall hdiv
    have ht := Nat.totient_pos.mpr hod.pos
    rw [step]
    exact ⟨h4,by omega,by omega,(Nat.mul_le_mul_right _ (Nat.le_add_left L _)).trans hphi⟩

end Erdos411.Slow
