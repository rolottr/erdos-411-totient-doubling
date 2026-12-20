import Erdos411.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas

namespace Erdos411

open Filter Nat

/-- 2-adic valuation of `n` (returns `0` when `n = 0`). -/
def val2 (n : ℕ) : ℕ := n.factorization 2

/-- Odd part of `n`: `n / 2 ^ val2 n`. -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ val2 n

/-- Numerator of the odd-part transition: `2 * u + φ u`. -/
def stepNum (u : ℕ) : ℕ := 2 * u + Nat.totient u

/-- 2-adic valuation of `2 * u + φ u`. -/
def stepVal (u : ℕ) : ℕ := val2 (stepNum u)

/-- Deterministic odd-part transition map `T(u) = oddPart (2 * u + φ u)`. -/
def T (u : ℕ) : ℕ := oddPart (stepNum u)

theorem two_pow_val2_mul_oddPart (n : ℕ) : 2 ^ val2 n * oddPart n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 2

theorem oddPart_pos {n : ℕ} (hn : n ≠ 0) : 0 < oddPart n :=
  Nat.ordCompl_pos 2 hn

theorem not_two_dvd_oddPart {n : ℕ} (hn : n ≠ 0) : ¬ 2 ∣ oddPart n :=
  Nat.not_dvd_ordCompl Nat.prime_two hn

theorem odd_oddPart {n : ℕ} (hn : n ≠ 0) : Odd (oddPart n) := by
  exact Nat.odd_iff.mpr (by
    have h := not_two_dvd_oddPart hn
    omega)

theorem val2_pos_of_even {n : ℕ} (hn : n ≠ 0) (he : Even n) : 1 ≤ val2 n := by
  have hd : 2 ∣ n := he.two_dvd
  have hne : n.factorization 2 ≠ 0 := by
    rw [Finsupp.mem_support_iff.symm, Nat.support_factorization]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn⟩
  unfold val2
  omega

theorem val2_two_pow_mul {a u : ℕ} (hu : Odd u) : val2 (2 ^ a * u) = a := by
  have hu0 : u ≠ 0 := by rcases hu with ⟨t, rfl⟩; omega
  have hnd : ¬ 2 ∣ u := by rcases hu with ⟨t, rfl⟩; omega
  unfold val2
  rw [Nat.factorization_mul (pow_ne_zero a (by decide)) hu0]
  simp only [Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
    Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

theorem oddPart_two_pow_mul {a u : ℕ} (hu : Odd u) : oddPart (2 ^ a * u) = u := by
  unfold oddPart
  rw [val2_two_pow_mul hu, Nat.mul_div_right u (pow_pos (by decide) a)]

theorem val2_two_mul {n : ℕ} (hn : n ≠ 0) : val2 (2 * n) = val2 n + 1 := by
  unfold val2
  rw [Nat.factorization_mul (by decide) hn]
  simp only [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]
  omega

theorem oddPart_two_mul {n : ℕ} (hn : n ≠ 0) : oddPart (2 * n) = oddPart n := by
  have h1 : 2 ^ val2 n * oddPart n = n := two_pow_val2_mul_oddPart n
  have h2 : 2 * n = 2 ^ (val2 n + 1) * oddPart n := by
    rw [pow_succ', mul_assoc, h1]
  rw [h2, oddPart_two_pow_mul (odd_oddPart hn)]

theorem stepNum_pos {u : ℕ} (hu : 0 < u) : 0 < stepNum u := by
  unfold stepNum
  omega

theorem odd_T {u : ℕ} (hu : 0 < u) : Odd (T u) :=
  odd_oddPart (ne_of_gt (stepNum_pos hu))

theorem T_pos {u : ℕ} (hu : 0 < u) : 0 < T u :=
  oddPart_pos (ne_of_gt (stepNum_pos hu))

theorem two_pow_stepVal_mul_T (u : ℕ) : 2 ^ stepVal u * T u = stepNum u :=
  two_pow_val2_mul_oddPart (stepNum u)

/-- Exact action of `g` on `2 ^ a * u` for `a ≥ 1` and `u` odd. -/
theorem g_two_pow_mul_odd {a u : ℕ} (ha : 1 ≤ a) (hu : Odd u) :
    g (2 ^ a * u) = 2 ^ (a - 1 + stepVal u) * T u := by
  unfold g
  have hcop2 : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rcases hu with ⟨t, rfl⟩; omega)
  have hcop : Nat.Coprime (2 ^ a) u := hcop2.pow_left a
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (by omega)]
  have ha' : a = (a - 1) + 1 := by omega
  have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by
    conv_lhs => rw [ha', pow_succ]
  have hfactor : 2 ^ a * u + 2 ^ (a - 1) * (2 - 1) * Nat.totient u =
      2 ^ (a - 1) * stepNum u := by
    unfold stepNum
    rw [h2a]
    ring
  rw [hfactor, ← two_pow_stepVal_mul_T u, ← mul_assoc, ← pow_add]

theorem val2_g_even {m : ℕ} (hm : 0 < m) (he : Even m) :
    val2 (g m) + 1 = val2 m + stepVal (oddPart m) := by
  have hm0 : m ≠ 0 := ne_of_gt hm
  have ha : 1 ≤ val2 m := val2_pos_of_even hm0 he
  have hu : Odd (oddPart m) := odd_oddPart hm0
  have hupos : 0 < oddPart m := oddPart_pos hm0
  have hdecomp : m = 2 ^ val2 m * oddPart m := (two_pow_val2_mul_oddPart m).symm
  conv_lhs => rw [hdecomp, g_two_pow_mul_odd ha hu]
  rw [val2_two_pow_mul (odd_T hupos)]
  omega

theorem oddPart_g_even {m : ℕ} (hm : 0 < m) (he : Even m) :
    oddPart (g m) = T (oddPart m) := by
  have hm0 : m ≠ 0 := ne_of_gt hm
  have ha : 1 ≤ val2 m := val2_pos_of_even hm0 he
  have hu : Odd (oddPart m) := odd_oddPart hm0
  have hupos : 0 < oddPart m := oddPart_pos hm0
  have hdecomp : m = 2 ^ val2 m * oddPart m := (two_pow_val2_mul_oddPart m).symm
  conv_lhs => rw [hdecomp, g_two_pow_mul_odd ha hu]
  rw [oddPart_two_pow_mul (odd_T hupos)]

theorem oddPart_iterate_eq_T_iterate {n : ℕ} (hn : 4 ≤ n) (he : Even n) (k : ℕ) :
    oddPart (g^[k] n) = T^[k] (oddPart n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hstep := iterate_even_ge_four hn he k
    rw [oddPart_g_even (by omega) hstep.1, ih]

theorem val2_iterate_telescope {n : ℕ} (hn : 4 ≤ n) (he : Even n) (K m : ℕ) :
    val2 (g^[K + m] n) + m =
      val2 (g^[K] n) + ∑ i ∈ Finset.range m, stepVal (oddPart (g^[K + i] n)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep := iterate_even_ge_four hn he (K + m)
    have h1 : val2 (g^[K + (m + 1)] n) + 1 =
        val2 (g^[K + m] n) + stepVal (oddPart (g^[K + m] n)) := by
      have : K + (m + 1) = (K + m) + 1 := by omega
      rw [this, Function.iterate_succ_apply']
      exact val2_g_even (by omega) hstep.1
    omega

/-- Valuation-Budget and Product-Identity Theorem for arbitrary period `r`. -/
theorem valuation_budget_and_product_identity {n r : ℕ} (h : IsEventualDoubling n r) :
    ∃ K, (∀ k, K ≤ k → g^[k + r] n = 2 * g^[k] n) ∧
      (∀ i, oddPart (g^[K + (i + 1)] n) = T (oddPart (g^[K + i] n))) ∧
      (∀ i, oddPart (g^[K + (i + r)] n) = oddPart (g^[K + i] n)) ∧
      (∑ i ∈ Finset.range r, stepVal (oddPart (g^[K + i] n)) = r + 1) ∧
      (∏ i ∈ Finset.range r, stepNum (oddPart (g^[K + i] n)) =
        2 ^ (r + 1) * ∏ i ∈ Finset.range r, oddPart (g^[K + i] n)) := by
  have ⟨he, hge4⟩ := even_and_ge_four_of_eventual_doubling h
  obtain ⟨hn, hr, hev⟩ := h
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  refine ⟨K, hK, ?_, ?_, ?_, ?_⟩
  · intro i
    have hst := iterate_even_ge_four hge4 he (K + i)
    have : K + (i + 1) = (K + i) + 1 := by omega
    rw [this, Function.iterate_succ_apply']
    exact oddPart_g_even (by omega) hst.1
  · intro i
    have hst := iterate_even_ge_four hge4 he (K + i)
    have hrew : K + (i + r) = (K + i) + r := by omega
    rw [hrew, hK (K + i) (by omega), oddPart_two_mul (by omega)]
  · have htel := val2_iterate_telescope hge4 he K r
    have hst := iterate_even_ge_four hge4 he K
    rw [hK K (le_refl K), val2_two_mul (by omega)] at htel
    omega
  · have htel := val2_iterate_telescope hge4 he K r
    have hst := iterate_even_ge_four hge4 he K
    rw [hK K (le_refl K), val2_two_mul (by omega)] at htel
    have hsum : ∑ i ∈ Finset.range r, stepVal (oddPart (g^[K + i] n)) = r + 1 := by omega
    have hstep_each : ∀ i ∈ Finset.range r,
        stepNum (oddPart (g^[K + i] n)) =
          2 ^ stepVal (oddPart (g^[K + i] n)) * oddPart (g^[K + (i + 1)] n) := by
      intro i _
      have hst_i := iterate_even_ge_four hge4 he (K + i)
      have hrew : K + (i + 1) = (K + i) + 1 := by omega
      rw [hrew, Function.iterate_succ_apply', oddPart_g_even (by omega) hst_i.1]
      exact (two_pow_stepVal_mul_T _).symm
    rw [Finset.prod_congr rfl hstep_each, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
    congr 1
    -- Shift product over range r using periodicity oddPart (g^[K + r] n) = oddPart (g^[K] n)
    have hper0 : oddPart (g^[K + r] n) = oddPart (g^[K] n) := by
      rw [hK K (le_refl K), oddPart_two_mul (by omega)]
    cases r with
    | zero => omega
    | succ r' =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ']
      simp only [add_zero]
      rw [hper0, mul_comm]

/-- Minimal Period Theorem: for any eventual doubling solution `(n, r)`, the minimal period
of `T` on the eventual odd-part cycle equals `r` exactly (no proper subperiods). -/
theorem minimal_period_eq_r {n r K : ℕ} (h : IsEventualDoubling n r)
    (hK : ∀ k, K ≤ k → g^[k + r] n = 2 * g^[k] n) :
    Function.minimalPeriod T (oddPart (g^[K] n)) = r := by
  have ⟨he, hge4⟩ := even_and_ge_four_of_eventual_doubling h
  obtain ⟨hn, hr, _⟩ := h
  let u0 := oddPart (g^[K] n)
  have hu_iter : ∀ i, oddPart (g^[K + i] n) = T^[i] u0 := by
    intro i
    have hst := iterate_even_ge_four hge4 he K
    have : g^[K + i] n = g^[i] (g^[K] n) := by
      rw [add_comm, Function.iterate_add_apply]
    rw [this, oddPart_iterate_eq_T_iterate hst.2 hst.1 i]
  have hper_r : Function.IsPeriodicPt T r u0 := by
    change T^[r] u0 = u0
    rw [← hu_iter r, hK K (le_refl K)]
    have hst := iterate_even_ge_four hge4 he K
    exact oddPart_two_mul (by omega)
  let d := Function.minimalPeriod T u0
  have hd_dvd : d ∣ r := hper_r.minimalPeriod_dvd
  have hd_pos : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts (by
    exact ⟨r, hr, hper_r⟩)
  obtain ⟨t, ht⟩ := hd_dvd
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · simp at ht; omega
    · exact htp
  -- Compute sum of stepVal over r = d * t as t times sum over d
  have hper_d : ∀ i, T^[i + d] u0 = T^[i] u0 := by
    intro i
    rw [Function.iterate_add_apply]
    have hmd : T^[d] u0 = u0 := Function.iterate_minimalPeriod
    rw [hmd]
  have hsum_block : ∀ m,
      ∑ i ∈ Finset.range (d * m), stepVal (T^[i] u0) =
        m * ∑ i ∈ Finset.range d, stepVal (T^[i] u0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have hshift : ∑ i ∈ Finset.range d, stepVal (T^[d * m + i] u0) =
          ∑ i ∈ Finset.range d, stepVal (T^[i] u0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        clear ih
        induction m with
        | zero => simp
        | succ m' ihm' =>
          have : d * (m' + 1) + i = (d * m' + i) + d := by ring
          rw [this, hper_d, ihm']
      rw [hshift]
      ring
  have htel := val2_iterate_telescope hge4 he K r
  have hst := iterate_even_ge_four hge4 he K
  rw [hK K (le_refl K), val2_two_mul (by omega)] at htel
  have hsum_r : ∑ i ∈ Finset.range r, stepVal (T^[i] u0) = r + 1 := by
    have hcongr : ∑ i ∈ Finset.range r, stepVal (oddPart (g^[K + i] n)) =
        ∑ i ∈ Finset.range r, stepVal (T^[i] u0) :=
      Finset.sum_congr rfl fun i _ => by rw [hu_iter i]
    omega
  rw [ht, hsum_block t] at hsum_r
  -- Now t * S = d * t + 1, so t ∣ 1, hence t = 1!
  have ht_dvd_one : t ∣ 1 := by
    have h1 : t ∣ t * ∑ i ∈ Finset.range d, stepVal (T^[i] u0) := dvd_mul_right _ _
    have h2 : t ∣ d * t := dvd_mul_left _ _
    rw [hsum_r] at h1
    exact (Nat.dvd_add_right h2).mp h1
  have ht1 : t = 1 := Nat.dvd_one.mp ht_dvd_one
  rw [ht1, mul_one] at ht
  exact ht.symm

-- Base values at u = 1 and u = 3
theorem stepNum_one : stepNum 1 = 3 := by decide
theorem stepVal_one : stepVal 1 = 0 := by
  unfold stepVal val2
  rw [stepNum_one]
  exact Nat.factorization_eq_zero_of_not_dvd (by decide)

theorem T_one : T 1 = 3 := by
  unfold T oddPart
  rw [stepNum_one]
  change 3 / 2 ^ stepVal 1 = 3
  rw [stepVal_one]
  decide

theorem stepNum_three : stepNum 3 = 8 := by decide
theorem stepVal_three : stepVal 3 = 3 := by
  unfold stepVal val2
  rw [stepNum_three]
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  rw [h8, Nat.Prime.factorization_pow Nat.prime_two]
  simp

theorem T_three : T 3 = 1 := by
  unfold T oddPart
  rw [stepNum_three]
  change 8 / 2 ^ stepVal 3 = 1
  rw [stepVal_three]
  decide

theorem minimalPeriod_T_one : Function.minimalPeriod T 1 = 2 := by
  have h2 : Function.IsPeriodicPt T 2 1 := by
    change T (T 1) = 1
    rw [T_one, T_three]
  have hdvd : Function.minimalPeriod T 1 ∣ 2 := h2.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod T 1 :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨2, by decide, h2⟩
  have hne1 : Function.minimalPeriod T 1 ≠ 1 := by
    intro h1
    have hp1 : T 1 = 1 := by
      have := Function.iterate_minimalPeriod (f := T) (x := 1)
      rw [h1, Function.iterate_one] at this
      exact this
    rw [T_one] at hp1
    omega
  have hle : Function.minimalPeriod T 1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- For odd `u ≥ 3`, `stepVal u ≥ 1`. -/
theorem stepVal_ge_one_of_odd_ge_three {u : ℕ} (_hu : Odd u) (hge : 3 ≤ u) :
    1 ≤ stepVal u := by
  have hev_phi : Even (Nat.totient u) := Nat.totient_even (by omega)
  have hev_sn : Even (stepNum u) := by
    unfold stepNum
    exact (even_two_mul u).add hev_phi
  exact val2_pos_of_even (ne_of_gt (stepNum_pos (by omega))) hev_sn

/-- For odd `u ≥ 3`, `stepVal u = 1 ↔ 4 ∣ φ u`. -/
theorem stepVal_eq_one_iff_four_dvd_totient {u : ℕ} (hu : Odd u) (hge : 3 ≤ u) :
    stepVal u = 1 ↔ 4 ∣ Nat.totient u := by
  have hge1 : 1 ≤ stepVal u := stepVal_ge_one_of_odd_ge_three hu hge
  have hsn0 : stepNum u ≠ 0 := ne_of_gt (stepNum_pos (by omega))
  have hge2_iff : 2 ≤ stepVal u ↔ 4 ∣ stepNum u := by
    constructor
    · intro h2
      have hd : 2 ^ 2 ∣ 2 ^ stepVal u := pow_dvd_pow 2 h2
      have hmul := two_pow_stepVal_mul_T u
      rw [← hmul]
      exact dvd_mul_of_dvd_left hd _
    · intro h4
      have h4' : 2 ^ 2 ∣ stepNum u := h4
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hsn0).mp h4'
  have hmod : 4 ∣ stepNum u ↔ ¬ (4 ∣ Nat.totient u) := by
    have hev_phi : 2 ∣ Nat.totient u := (Nat.totient_even (by omega)).two_dvd
    unfold stepNum
    rcases hu with ⟨t, rfl⟩
    rcases hev_phi with ⟨s, hs⟩
    rw [hs]
    omega
  constructor
  · intro h1
    by_contra hnd
    have h4 : 4 ∣ stepNum u := hmod.mpr hnd
    have h2 : 2 ≤ stepVal u := hge2_iff.mpr h4
    omega
  · intro h4phi
    have hnot4 : ¬ (4 ∣ stepNum u) := fun h => hmod.mp h h4phi
    have hnot2 : ¬ (2 ≤ stepVal u) := fun h2 => hnot4 (hge2_iff.mp h2)
    omega

/-- When `stepVal u = 1`, `2 * T u = 2 * u + φ u` and `u < T u`. -/
theorem stepVal_eq_one_transition {u : ℕ} (hu : 0 < u) (hsv : stepVal u = 1) :
    2 * T u = 2 * u + Nat.totient u ∧ u < T u := by
  have h := two_pow_stepVal_mul_T u
  rw [hsv, pow_one] at h
  have hphi_pos : 0 < Nat.totient u := Nat.totient_pos.mpr hu
  exact ⟨h, by unfold stepNum at h; omega⟩

/-- Classification of odd `u ≥ 3` with `¬ 4 ∣ φ u`: exactly odd prime powers `p ^ e` with `p % 4 = 3`. -/
theorem odd_not_four_dvd_totient_iff {u : ℕ} (hu : Odd u) (hge : 3 ≤ u) :
    ¬ (4 ∣ Nat.totient u) ↔ ∃ p e, p.Prime ∧ p % 4 = 3 ∧ 1 ≤ e ∧ u = p ^ e := by
  constructor
  · intro hnd4
    have hu0 : u ≠ 0 := by omega
    have hne : u.primeFactors.Nonempty := by
      have hp := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
      rcases hp with ⟨p, hp, hpd⟩
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hu0⟩⟩
    -- u cannot have two distinct prime factors, else 4 ∣ φ u
    have hcard : u.primeFactors.card ≤ 1 := by
      by_contra hgt
      have hge2 : 1 < u.primeFactors.card := by omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hge2
      have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
      have hpd : p ∣ u := (Nat.mem_primeFactors.mp hp).2.1
      have hqd : q ∣ u := (Nat.mem_primeFactors.mp hq).2.1
      have hp_ne2 : p ≠ 2 := by
        intro h2; subst h2; rcases hu with ⟨t, rfl⟩; omega
      have hq_ne2 : q ≠ 2 := by
        intro h2; subst h2; rcases hu with ⟨t, rfl⟩; omega
      have hp_odd : Odd p := hpp.odd_of_ne_two hp_ne2
      have hq_odd : Odd q := hqp.odd_of_ne_two hq_ne2
      -- Split off p^a and q^b from u
      let a := u.factorization p
      let b := u.factorization q
      have ha : 1 ≤ a := by
        have := (Nat.mem_primeFactors.mp hp)
        have hne0 : u.factorization p ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
        omega
      have hb : 1 ≤ b := by
        have hne0 : u.factorization q ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hq
        omega
      have hd_pa : p ^ a ∣ u := Nat.ordProj_dvd u p
      have hd_qb : q ^ b ∣ u := Nat.ordProj_dvd u q
      have hcop_pq : Nat.Coprime (p ^ a) (q ^ b) :=
        ((Nat.coprime_primes hpp hqp).mpr hpq).pow a b
      have hd_prod : p ^ a * q ^ b ∣ u := hcop_pq.mul_dvd_of_dvd_of_dvd hd_pa hd_qb
      obtain ⟨w, hw⟩ := hd_prod
      have hcop_w : Nat.Coprime (p ^ a * q ^ b) w := by
        have hndp : ¬ p ∣ w := by
          intro hpw
          have hpow : p ^ (a + 1) ∣ u := by
            rw [hw, pow_succ]
            rcases hpw with ⟨w', rfl⟩
            exact ⟨q ^ b * w', by ring⟩
          have hle := (hpp.pow_dvd_iff_le_factorization hu0).mp hpow
          omega
        have hndq : ¬ q ∣ w := by
          intro hqw
          have hpow : q ^ (b + 1) ∣ u := by
            rw [hw, pow_succ]
            rcases hqw with ⟨w', rfl⟩
            exact ⟨p ^ a * w', by ring⟩
          have hle := (hqp.pow_dvd_iff_le_factorization hu0).mp hpow
          omega
        exact ((hpp.coprime_iff_not_dvd.mpr hndp).pow_left a).mul_left
          ((hqp.coprime_iff_not_dvd.mpr hndq).pow_left b)
      have hphi_eq : Nat.totient u = Nat.totient (p ^ a) * Nat.totient (q ^ b) * Nat.totient w := by
        rw [hw, Nat.totient_mul hcop_w, Nat.totient_mul hcop_pq]
      have h2p : 2 ∣ Nat.totient (p ^ a) := by
        rw [Nat.totient_prime_pow hpp ha]
        rcases hp_odd with ⟨t, rfl⟩
        exact dvd_mul_of_dvd_right ⟨t, by omega⟩ _
      have h2q : 2 ∣ Nat.totient (q ^ b) := by
        rw [Nat.totient_prime_pow hqp hb]
        rcases hq_odd with ⟨t, rfl⟩
        exact dvd_mul_of_dvd_right ⟨t, by omega⟩ _
      have h4u : 4 ∣ Nat.totient u := by
        rw [hphi_eq]
        rcases h2p with ⟨x, hx⟩
        rcases h2q with ⟨y, hy⟩
        exact ⟨x * y * Nat.totient w, by rw [hx, hy]; ring⟩
      exact hnd4 h4u
    have hcard1 : u.primeFactors.card = 1 :=
      le_antisymm hcard (Finset.one_le_card.mpr hne)
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ u.primeFactors := by rw [hp_eq]; simp
    have hpp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
    have he_pos : 1 ≤ u.factorization p := by
      have hne0 : u.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp_mem
      omega
    have hu_pow : u = p ^ (u.factorization p) := by
      have hprod := Nat.prod_factorization_pow_eq_self hu0
      rw [Finsupp.prod, Nat.support_factorization, hp_eq, Finset.prod_singleton] at hprod
      exact hprod.symm
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2
      have h2d : 2 ∣ u := (Nat.mem_primeFactors.mp hp_mem).2.1
      rcases hu with ⟨t, rfl⟩; omega
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp_ne2)
    have hp_mod4 : p % 4 = 3 := by
      have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hcases with h1 | h3
      · exfalso
        apply hnd4
        rw [hu_pow, Nat.totient_prime_pow hpp he_pos]
        exact dvd_mul_of_dvd_right (by omega : 4 ∣ p - 1) _
      · exact h3
    exact ⟨p, u.factorization p, hpp, hp_mod4, he_pos, hu_pow⟩
  · rintro ⟨p, e, hpp, hmod, he, rfl⟩ h4
    rw [Nat.totient_prime_pow hpp he] at h4
    have hpow_odd : p ^ (e - 1) % 2 = 1 := by
      have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
      exact Nat.odd_iff.mp (hp_odd.pow)
    have hpm1_mod4 : (p - 1) % 4 = 2 := by omega
    have h4mod : (p ^ (e - 1) * (p - 1)) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    have hcalc : (p ^ (e - 1) * (p - 1)) % 4 = ((p ^ (e - 1) % 4) * ((p - 1) % 4)) % 4 :=
      Nat.mul_mod _ _ 4
    rw [hpm1_mod4] at hcalc
    have hcases : p ^ (e - 1) % 4 = 1 ∨ p ^ (e - 1) % 4 = 3 := by omega
    rcases hcases with h | h <;> rw [h] at hcalc <;> omega

/-- Exact formula for `stepNum (p ^ e)` when `p` is prime and `e ≥ 1`. -/
theorem stepNum_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    stepNum (p ^ e) = p ^ (e - 1) * (3 * p - 1) := by
  unfold stepNum
  rw [Nat.totient_prime_pow hp he]
  have hp1 : 1 ≤ p := hp.one_le
  have hpe : p ^ e = p ^ (e - 1) * p := by
    have : e = (e - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
  rw [hpe]
  zify [hp1, show 1 ≤ 3 * p by omega]
  ring

/-- For odd `u ≥ 3`, `stepVal u = 2 ↔ ∃ p e, p.Prime ∧ p % 8 = 7 ∧ 1 ≤ e ∧ u = p ^ e`. -/
theorem stepVal_eq_two_iff {u : ℕ} (hu : Odd u) (hge : 3 ≤ u) :
    stepVal u = 2 ↔ ∃ p e, p.Prime ∧ p % 8 = 7 ∧ 1 ≤ e ∧ u = p ^ e := by
  have hge1 : 1 ≤ stepVal u := stepVal_ge_one_of_odd_ge_three hu hge
  constructor
  · intro hsv2
    have hne1 : stepVal u ≠ 1 := by omega
    have hnd4 : ¬ (4 ∣ Nat.totient u) :=
      fun h => hne1 ((stepVal_eq_one_iff_four_dvd_totient hu hge).mpr h)
    obtain ⟨p, e, hpp, hmod4, he, rfl⟩ := (odd_not_four_dvd_totient_iff hu hge).mp hnd4
    have hsn : stepNum (p ^ e) = p ^ (e - 1) * (3 * p - 1) := stepNum_prime_pow hpp he
    have hp_odd : Odd (p ^ (e - 1)) := (Nat.odd_iff.mpr (by omega : p % 2 = 1)).pow
    have hval_eq : stepVal (p ^ e) = val2 (3 * p - 1) := by
      unfold stepVal val2
      rw [hsn, Nat.factorization_mul (pow_ne_zero _ hpp.ne_zero) (by have := hpp.two_le; omega)]
      simp only [Finsupp.add_apply]
      have h0 : (p ^ (e - 1)).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by rcases hp_odd with ⟨t, ht⟩; omega)
      omega
    have hmod8 : p % 8 = 7 := by
      have hcases : p % 8 = 3 ∨ p % 8 = 7 := by omega
      rcases hcases with h3 | h7
      · exfalso
        have h8 : 2 ^ 3 ∣ 3 * p - 1 := by omega
        have hge3 : 3 ≤ val2 (3 * p - 1) :=
          (Nat.prime_two.pow_dvd_iff_le_factorization (by have := hpp.two_le; omega)).mp h8
        omega
      · exact h7
    exact ⟨p, e, hpp, hmod8, he, rfl⟩
  · rintro ⟨p, e, hpp, hmod8, he, rfl⟩
    have hsn : stepNum (p ^ e) = p ^ (e - 1) * (3 * p - 1) := stepNum_prime_pow hpp he
    have hp_odd : Odd (p ^ (e - 1)) := (Nat.odd_iff.mpr (by omega : p % 2 = 1)).pow
    have hval_eq : stepVal (p ^ e) = val2 (3 * p - 1) := by
      unfold stepVal val2
      rw [hsn, Nat.factorization_mul (pow_ne_zero _ hpp.ne_zero) (by have := hpp.two_le; omega)]
      simp only [Finsupp.add_apply]
      have h0 : (p ^ (e - 1)).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by rcases hp_odd with ⟨t, ht⟩; omega)
      omega
    rw [hval_eq]
    have hne0 : 3 * p - 1 ≠ 0 := by have := hpp.two_le; omega
    have h4 : 2 ^ 2 ∣ 3 * p - 1 := by omega
    have hnot8 : ¬ (2 ^ 3 ∣ 3 * p - 1) := by omega
    have hge2 : 2 ≤ val2 (3 * p - 1) :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hne0).mp h4
    have hlt3 : ¬ (3 ≤ val2 (3 * p - 1)) := fun h3 =>
      hnot8 ((Nat.prime_two.pow_dvd_iff_le_factorization hne0).mpr h3)
    omega

/-- Helper: if a sum of `r` natural numbers equals `1`, there is a unique index with value `1`
and all others are `0`. -/
lemma exists_unique_one_of_sum_eq_one {r : ℕ} {f : ℕ → ℕ}
    (hsum : ∑ i ∈ Finset.range r, f i = 1) :
    ∃ j < r, f j = 1 ∧ ∀ i < r, i ≠ j → f i = 0 := by
  have hex : ∃ j ∈ Finset.range r, f j ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i ∈ Finset.range r, f i = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨j, hj_mem, hj_ne⟩ := hex
  have hj_lt : j < r := Finset.mem_range.mp hj_mem
  have hsplit : f j + ∑ i ∈ (Finset.range r).erase j, f i = 1 := by
    rw [Finset.add_sum_erase _ _ hj_mem, hsum]
  have hfj : f j = 1 := by omega
  have hrest : ∑ i ∈ (Finset.range r).erase j, f i = 0 := by omega
  refine ⟨j, hj_lt, hfj, fun i hi hne => ?_⟩
  have hi_mem : i ∈ (Finset.range r).erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr hi⟩
  exact (Finset.sum_eq_zero_iff.mp hrest) i hi_mem

/-- **Universal Prime-Power Bottleneck Theorem (for all `r ≥ 1`):**
Every eventual doubling orbit `(n, r)` either has `r = 2` and enters the `{1, 3}` cycle
(i.e. `2^l * 2` or `2^l * 3`), OR has `r ≥ 2` and projects to a periodic odd-part cycle of
exact minimal period `r` with a unique maximum `u_{r-1} = p ^ e` (`p ≡ 7 (mod 8)` prime, `e ≥ 1`),
minimum `u_0 = p^{e-1} (3p - 1) / 4` coprime to `3`, and `r - 1` strictly increasing `4 ∣ φ(u_i)`
steps `2 u_{i+1} = 2 u_i + φ(u_i)`. -/
theorem universal_prime_power_bottleneck {n r : ℕ} (h : IsEventualDoubling n r) :
    (r = 2 ∧ ∃ j l, 1 ≤ l ∧ (g^[j] n = 2 ^ l * 2 ∨ g^[j] n = 2 ^ l * 3)) ∨
    (2 ≤ r ∧ ∃ K p e, p.Prime ∧ p % 8 = 7 ∧ 1 ≤ e ∧
      (∀ k, K ≤ k → g^[k + r] n = 2 * g^[k] n) ∧
      oddPart (g^[K + (r - 1)] n) = p ^ e ∧
      4 * oddPart (g^[K] n) = p ^ (e - 1) * (3 * p - 1) ∧
      ¬ (3 ∣ oddPart (g^[K] n)) ∧
      (∀ i < r - 1,
        4 ∣ Nat.totient (oddPart (g^[K + i] n)) ∧
        2 * oddPart (g^[K + (i + 1)] n) =
          2 * oddPart (g^[K + i] n) + Nat.totient (oddPart (g^[K + i] n)) ∧
        oddPart (g^[K + i] n) < oddPart (g^[K + (i + 1)] n)) ∧
      (∀ i, oddPart (g^[K + (i + 1)] n) = T (oddPart (g^[K + i] n)) ∧
            oddPart (g^[K + (i + r)] n) = oddPart (g^[K + i] n))) := by
  have ⟨he, hge4⟩ := even_and_ge_four_of_eventual_doubling h
  have hr_ge2 : 2 ≤ r := by
    rcases h with ⟨hn, hr, hev⟩
    by_contra hlt
    have hr1 : r = 1 := by omega
    subst hr1
    exact no_solution_r_eq_one n hn hev
  obtain ⟨K, hK, hTstep, hper, hsum, _⟩ := valuation_budget_and_product_identity h
  -- Case split on whether 1 appears in {oddPart (g^[K + i] n) | i < r}
  by_cases h1 : ∃ i < r, oddPart (g^[K + i] n) = 1
  · left
    obtain ⟨i, hi, hui⟩ := h1
    have hKi : ∀ k, K + i ≤ k → g^[k + r] n = 2 * g^[k] n := fun k hk => hK k (by omega)
    have hmin := minimal_period_eq_r h hKi
    rw [hui, minimalPeriod_T_one] at hmin
    have hst := iterate_even_ge_four hge4 he (K + i)
    have ha_ge2 : 2 ≤ val2 (g^[K + i] n) := by
      have hdec := two_pow_val2_mul_oddPart (g^[K + i] n)
      rw [hui, mul_one] at hdec
      have hge4' : 4 ≤ 2 ^ val2 (g^[K + i] n) := by omega
      by_contra hlt2
      have hle1 : val2 (g^[K + i] n) ≤ 1 := by omega
      interval_cases (val2 (g^[K + i] n)) <;> omega
    refine ⟨hmin.symm, K + i, val2 (g^[K + i] n) - 1, by omega, Or.inl ?_⟩
    have hdec := two_pow_val2_mul_oddPart (g^[K + i] n)
    rw [hui, mul_one] at hdec
    have hpow : 2 ^ val2 (g^[K + i] n) = 2 ^ (val2 (g^[K + i] n) - 1) * 2 := by
      have : val2 (g^[K + i] n) = (val2 (g^[K + i] n) - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    omega
  · right
    push Not at h1
    have hall_ge3 : ∀ i < r, 3 ≤ oddPart (g^[K + i] n) ∧ Odd (oddPart (g^[K + i] n)) := by
      intro i hi
      have hst := iterate_even_ge_four hge4 he (K + i)
      have hodd := odd_oddPart (by omega : g^[K + i] n ≠ 0)
      have hne1 := h1 i hi
      rcases hodd with ⟨t, ht⟩
      exact ⟨by omega, ⟨t, ht⟩⟩
    have hall_sv : ∀ i < r, 1 ≤ stepVal (oddPart (g^[K + i] n)) := fun i hi =>
      stepVal_ge_one_of_odd_ge_three (hall_ge3 i hi).2 (hall_ge3 i hi).1
    -- Define excess d i = stepVal (u_i) - 1; its sum over range r equals 1
    let d : ℕ → ℕ := fun i => stepVal (oddPart (g^[K + i] n)) - 1
    have hd_sum : ∑ i ∈ Finset.range r, d i = 1 := by
      have h1sum : ∑ i ∈ Finset.range r, (d i + 1) = ∑ i ∈ Finset.range r, stepVal (oddPart (g^[K + i] n)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have := hall_sv i (Finset.mem_range.mp hi)
        dsimp [d]; omega
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1sum
      omega
    obtain ⟨j, hj_lt, hdj, hd_other⟩ := exists_unique_one_of_sum_eq_one hd_sum
    have hsv_j : stepVal (oddPart (g^[K + j] n)) = 2 := by
      have := hall_sv j hj_lt; dsimp [d] at hdj; omega
    obtain ⟨p, e, hpp, hmod8, he_pos, hpe_eq⟩ :=
      (stepVal_eq_two_iff (hall_ge3 j hj_lt).2 (hall_ge3 j hj_lt).1).mp hsv_j
    -- Shift K to K' = K + j + 1
    let K' := K + j + 1
    have hK' : ∀ k, K' ≤ k → g^[k + r] n = 2 * g^[k] n := fun k hk => hK k (by omega)
    have hTstep' : ∀ i, oddPart (g^[K' + (i + 1)] n) = T (oddPart (g^[K' + i] n)) := by
      intro i
      have h1 : K' + (i + 1) = K + ((j + 1 + i) + 1) := by omega
      have h2 : K' + i = K + (j + 1 + i) := by omega
      rw [h1, h2]
      exact hTstep (j + 1 + i)
    have hper' : ∀ i, oddPart (g^[K' + (i + r)] n) = oddPart (g^[K' + i] n) := by
      intro i
      have h1 : K' + (i + r) = K + ((j + 1 + i) + r) := by omega
      have h2 : K' + i = K + (j + 1 + i) := by omega
      rw [h1, h2]
      exact hper (j + 1 + i)
    have h_last : oddPart (g^[K' + (r - 1)] n) = p ^ e := by
      have hrew : K' + (r - 1) = K + (j + r) := by omega
      rw [hrew, hper j, hpe_eq]
    have h_first : 4 * oddPart (g^[K'] n) = p ^ (e - 1) * (3 * p - 1) := by
      have hrew : K' = K + (j + 1) := by omega
      rw [hrew, hTstep j, hpe_eq]
      have hmul := two_pow_stepVal_mul_T (oddPart (g^[K + j] n))
      rw [hsv_j, hpe_eq, stepNum_prime_pow hpp he_pos] at hmul
      norm_num at hmul
      exact hmul
    have h_not3 : ¬ (3 ∣ oddPart (g^[K'] n)) := by
      intro h3
      have h3r : 3 ∣ p ^ (e - 1) * (3 * p - 1) := by
        rw [← h_first]
        exact dvd_mul_of_dvd_right h3 4
      rcases Nat.prime_three.dvd_mul.mp h3r with h3p | h3m
      · have h3p' : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow h3p
        have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp h3p').symm
        omega
      · have hp1 : 1 ≤ p := hpp.one_le
        omega
    -- Every i < r - 1 shifts to some index ≠ j mod r, hence stepVal = 1
    have h_steps : ∀ i < r - 1,
        4 ∣ Nat.totient (oddPart (g^[K' + i] n)) ∧
        2 * oddPart (g^[K' + (i + 1)] n) =
          2 * oddPart (g^[K' + i] n) + Nat.totient (oddPart (g^[K' + i] n)) ∧
        oddPart (g^[K' + i] n) < oddPart (g^[K' + (i + 1)] n) := by
      intro i hi
      -- Find m < r with m ≠ j and oddPart (g^[K' + i] n) = oddPart (g^[K + m] n)
      have hex_m : ∃ m < r, m ≠ j ∧ oddPart (g^[K' + i] n) = oddPart (g^[K + m] n) := by
        by_cases hlt : j + 1 + i < r
        · refine ⟨j + 1 + i, hlt, by omega, ?_⟩
          have : K' + i = K + (j + 1 + i) := by omega
          rw [this]
        · refine ⟨j + 1 + i - r, by omega, by omega, ?_⟩
          have hrew : K' + i = K + ((j + 1 + i - r) + r) := by omega
          rw [hrew, hper (j + 1 + i - r)]
      obtain ⟨m, hm_lt, hm_ne, hm_eq⟩ := hex_m
      have hdm : d m = 0 := hd_other m hm_lt hm_ne
      have hsvm : stepVal (oddPart (g^[K + m] n)) = 1 := by
        have := hall_sv m hm_lt; dsimp [d] at hdm; omega
      have h4phi : 4 ∣ Nat.totient (oddPart (g^[K + m] n)) :=
        (stepVal_eq_one_iff_four_dvd_totient (hall_ge3 m hm_lt).2 (hall_ge3 m hm_lt).1).mp hsvm
      have htrans := stepVal_eq_one_transition (by have := (hall_ge3 m hm_lt).1; omega) hsvm
      refine ⟨?_, ?_, ?_⟩
      · rw [hm_eq]; exact h4phi
      · rw [hTstep' i, hm_eq]; exact htrans.1
      · rw [hTstep' i, hm_eq]; exact htrans.2
    exact ⟨hr_ge2, K', p, e, hpp, hmod8, he_pos, hK', h_last, h_first, h_not3, h_steps,
      fun i => ⟨hTstep' i, hper' i⟩⟩

end Erdos411
