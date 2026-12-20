import Erdos411.OddPart

namespace Erdos411

open Filter Nat

/-- Steinerberger–Hercher equivalence for `r = 2`: `g (g m) = 2 * m` iff `φ m + φ (m + φ m) = m`. -/
theorem r2_iff_totient_eq (m : ℕ) :
    g (g m) = 2 * m ↔ Nat.totient m + Nat.totient (m + Nat.totient m) = m := by
  unfold g
  omega

lemma prime_sq_dvd_imp_dvd_totient {q M : ℕ} (hq : q.Prime) (h2 : q * q ∣ M) :
    q ∣ Nat.totient M := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  have hq2 : q ^ 2 ∣ M := by simpa [sq] using h2
  have ha : 2 ≤ M.factorization q := (hq.pow_dvd_iff_le_factorization hM0).mp hq2
  have hdecomp : q ^ (M.factorization q) * (M / q ^ (M.factorization q)) = M :=
    Nat.ordProj_mul_ordCompl_eq_self M q
  have hcop : Nat.Coprime (q ^ (M.factorization q)) (M / q ^ (M.factorization q)) :=
    (Nat.coprime_ordCompl hq hM0).pow_left _
  rw [← hdecomp, Nat.totient_mul hcop, Nat.totient_prime_pow hq (by omega)]
  have hqd : q ∣ q ^ (M.factorization q - 1) := dvd_pow_self q (by omega)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqd _) _

lemma prime_dvd_imp_pred_dvd_totient {q M : ℕ} (hq : q.Prime) (hd : q ∣ M) :
    q - 1 ∣ Nat.totient M := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  have ha : 1 ≤ M.factorization q := by
    have hq1 : q ^ 1 ∣ M := by simpa using hd
    exact (hq.pow_dvd_iff_le_factorization hM0).mp hq1
  have hdecomp : q ^ (M.factorization q) * (M / q ^ (M.factorization q)) = M :=
    Nat.ordProj_mul_ordCompl_eq_self M q
  have hcop : Nat.Coprime (q ^ (M.factorization q)) (M / q ^ (M.factorization q)) :=
    (Nat.coprime_ordCompl hq hM0).pow_left _
  rw [← hdecomp, Nat.totient_mul hcop, Nat.totient_prime_pow hq ha]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

/-- Every odd solution to `3 * φ M = 2 * (M + 1)` is a cyclic number: `Nat.Coprime M (φ M)`. -/
theorem odd_r2_eq_coprime_totient {M : ℕ} (hodd : Odd M)
    (heq : 3 * Nat.totient M = 2 * (M + 1)) : Nat.Coprime M (Nat.totient M) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd M (Nat.totient M)
  have hdM : d ∣ M := Nat.gcd_dvd_left _ _
  have hdP : d ∣ Nat.totient M := Nat.gcd_dvd_right _ _
  have hd2 : d ∣ 2 := by
    have h1 : d ∣ 2 * M + 2 := by
      have : 3 * Nat.totient M = 2 * M + 2 := by omega
      rw [← this]
      exact dvd_mul_of_dvd_right hdP 3
    have h2 : d ∣ 2 * M := dvd_mul_of_dvd_right hdM 2
    exact (Nat.dvd_add_right h2).mp h1
  have hnot2 : ¬ (2 ∣ d) := by
    intro h2d
    have h2M : 2 ∣ M := dvd_trans h2d hdM
    rcases hodd with ⟨t, rfl⟩
    omega
  have hdle : d ≤ 2 := Nat.le_of_dvd (by decide) hd2
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd2 (by decide)
  omega

theorem coprime_totient_imp_squarefree {M : ℕ} (_hM : 0 < M)
    (hcop : Nat.Coprime M (Nat.totient M)) : Squarefree M := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpM : p ∣ M := dvd_trans (dvd_mul_right p p) hpp
  have hpP : p ∣ Nat.totient M := prime_sq_dvd_imp_dvd_totient hp hpp
  have hp1 : p ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hpM hpP
  exact hp.not_dvd_one hp1

theorem coprime_totient_imp_not_dvd_pred {M q₁ q₂ : ℕ}
    (hcop : Nat.Coprime M (Nat.totient M))
    (hq1 : q₁ ∈ M.primeFactors) (hq2 : q₂ ∈ M.primeFactors) :
    ¬ (q₁ ∣ q₂ - 1) := by
  intro hd
  have hq1p : q₁.Prime := (Nat.mem_primeFactors.mp hq1).1
  have hq2p : q₂.Prime := (Nat.mem_primeFactors.mp hq2).1
  have hq1M : q₁ ∣ M := (Nat.mem_primeFactors.mp hq1).2.1
  have hq2M : q₂ ∣ M := (Nat.mem_primeFactors.mp hq2).2.1
  have hq1P : q₁ ∣ Nat.totient M := dvd_trans hd (prime_dvd_imp_pred_dvd_totient hq2p hq2M)
  have hq1_one : q₁ ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hq1M hq1P
  exact hq1p.not_dvd_one hq1_one

/-- **Complete Structure Theorem for `r = 2`:**
Every `r = 2` eventual doubling orbit either enters the `{1, 3}` cycle, OR enters a cycle
`2^l * M → 2^l * p → 2^(l+1) * M` (odd parts `M ↔ p`) where `p ≡ 7 (mod 8)` is prime (no proper prime power `p^e`, `e ≥ 2`!),
`4 * M + 1 = 3 * p`, `3 * φ M = 2 * (M + 1)`, and `M` is odd, coprime to `3`, cyclic
(`Nat.Coprime M (φ M)`), and squarefree. -/
theorem r2_prime_and_cyclic_structure {n : ℕ} (h : IsEventualDoubling n 2) :
    (∃ j l, 1 ≤ l ∧ (g^[j] n = 2 ^ l * 2 ∨ g^[j] n = 2 ^ l * 3)) ∨
    (∃ K l p M, 1 ≤ l ∧ p.Prime ∧ p % 8 = 7 ∧ Odd M ∧ ¬ (3 ∣ M) ∧
      (∀ k, K ≤ k → g^[k + 2] n = 2 * g^[k] n) ∧
      g^[K] n = 2 ^ l * M ∧
      g^[K + 1] n = 2 ^ l * p ∧
      4 * M + 1 = 3 * p ∧
      3 * Nat.totient M = 2 * (M + 1) ∧
      2 * Nat.totient M = p + 1 ∧
      Nat.Coprime M (Nat.totient M) ∧
      Squarefree M ∧
      (∀ q₁ ∈ M.primeFactors, ∀ q₂ ∈ M.primeFactors, ¬ (q₁ ∣ q₂ - 1))) := by
  have ⟨he_n, hge4_n⟩ := even_and_ge_four_of_eventual_doubling h
  rcases universal_prime_power_bottleneck h with ⟨_, h13⟩ | ⟨_, K, p, e, hpp, hmod8, he_pos, hK, hlast, hfirst, hnot3, hsteps, _⟩
  · exact Or.inl h13
  · right
    have hstep0 := hsteps 0 (by decide)
    simp only [add_zero, zero_add] at hstep0 hlast
    set u0 := oddPart (g^[K] n)
    have h4phi : 4 ∣ Nat.totient u0 := hstep0.1
    have htrans : 2 * p ^ e = 2 * u0 + Nat.totient u0 := by
      rw [← hlast]; exact hstep0.2.1
    have hstK := iterate_even_ge_four hge4_n he_n K
    have hu0_odd : Odd u0 := odd_oddPart (by omega)
    have hu0_pos : 0 < u0 := oddPart_pos (by omega)
    -- Prove e = 1!
    have hp_ge7 : 7 ≤ p := by
      have := hpp.two_le; omega
    set M0 := (3 * p - 1) / 4
    have hM0_eq : 4 * M0 = 3 * p - 1 := by omega
    have hM0_ge5 : 5 ≤ M0 := by omega
    have hM0_lt_p : M0 < p := by omega
    have hu0_fac : u0 = p ^ (e - 1) * M0 := by
      have h4 : 4 * u0 = 4 * (p ^ (e - 1) * M0) := by
        rw [hfirst, ← hM0_eq]; ring
      omega
    have h2phi : 2 * Nat.totient u0 = p ^ (e - 1) * (p + 1) := by
      have hpe : p ^ e = p ^ (e - 1) * p := by
        have : e = (e - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      have h1 : 4 * p ^ e = 4 * u0 + 2 * Nat.totient u0 := by omega
      rw [hfirst, hpe] at h1
      have hsub : p ^ (e - 1) * (4 * p) = p ^ (e - 1) * (3 * p - 1) + p ^ (e - 1) * (p + 1) := by
        rw [← mul_add]; congr 1; omega
      have h4pe : 4 * (p ^ (e - 1) * p) = p ^ (e - 1) * (4 * p) := by ring
      omega
    have he1 : e = 1 := by
      by_contra hne1
      have he2 : 2 ≤ e := by omega
      have hcop_p_M0 : Nat.Coprime p M0 := by
        refine hpp.coprime_iff_not_dvd.mpr fun hpM => ?_
        have h1 : p ∣ 3 * p - 1 := by rw [← hM0_eq]; exact dvd_mul_of_dvd_right hpM 4
        have h2 : p ∣ 3 * p := dvd_mul_left p 3
        have h3 : p ∣ 1 := by
          have : 3 * p - 1 + 1 = 3 * p := by omega
          exact (Nat.dvd_add_right h1).mp (by rw [this]; exact h2)
        exact hpp.not_dvd_one h3
      have hcop_pow : Nat.Coprime (p ^ (e - 1)) M0 := hcop_p_M0.pow_left (e - 1)
      have hphi_u0 : Nat.totient u0 = p ^ (e - 2) * (p - 1) * Nat.totient M0 := by
        rw [hu0_fac, Nat.totient_mul hcop_pow, Nat.totient_prime_pow hpp (by omega)]
        have : e - 1 - 1 = e - 2 := by omega
        rw [this]
      rw [hphi_u0] at h2phi
      have hpow_split : p ^ (e - 1) = p ^ (e - 2) * p := by
        have : e - 1 = (e - 2) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      rw [hpow_split] at h2phi
      have hcancel : 2 * (p - 1) * Nat.totient M0 = p * (p + 1) := by
        have hpos : 0 < p ^ (e - 2) := pow_pos hpp.pos _
        have hrew : p ^ (e - 2) * (2 * (p - 1) * Nat.totient M0) = p ^ (e - 2) * (p * (p + 1)) := by
          linarith
        exact Nat.eq_of_mul_eq_mul_left hpos hrew
      have hp_dvd : p ∣ 2 * (p - 1) * Nat.totient M0 := by
        rw [hcancel]; exact dvd_mul_right p _
      have hp_not2 : ¬ (p ∣ 2) := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
      have hp_notpm1 : ¬ (p ∣ p - 1) := fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega
      have hp_dvd_phi : p ∣ Nat.totient M0 := by
        rcases hpp.dvd_mul.mp hp_dvd with h2pm1 | hphi
        · rcases hpp.dvd_mul.mp h2pm1 with h2 | hpm1
          · exact absurd h2 hp_not2
          · exact absurd hpm1 hp_notpm1
        · exact hphi
      have hphi_pos : 0 < Nat.totient M0 := Nat.totient_pos.mpr (by omega)
      have hphi_le : Nat.totient M0 ≤ M0 := Nat.totient_le M0
      have hle_p : p ≤ Nat.totient M0 := Nat.le_of_dvd hphi_pos hp_dvd_phi
      omega
    -- Now e = 1!
    subst he1
    simp only [pow_one, Nat.sub_self, pow_zero, one_mul] at hlast hfirst h2phi
    have h4M1 : 4 * u0 + 1 = 3 * p := by omega
    have h3phi : 3 * Nat.totient u0 = 2 * (u0 + 1) := by omega
    have hcop : Nat.Coprime u0 (Nat.totient u0) := odd_r2_eq_coprime_totient hu0_odd h3phi
    have hsf : Squarefree u0 := coprime_totient_imp_squarefree hu0_pos hcop
    have hcyc : ∀ q₁ ∈ u0.primeFactors, ∀ q₂ ∈ u0.primeFactors, ¬ (q₁ ∣ q₂ - 1) :=
      fun q₁ h1 q₂ h2 => coprime_totient_imp_not_dvd_pred hcop h1 h2
    -- Show val2 (g^[K + 1] n) = val2 (g^[K] n)
    set l := val2 (g^[K] n)
    have hl : 1 ≤ l := val2_pos_of_even (by omega) hstK.1
    have hgK : g^[K] n = 2 ^ l * u0 := (two_pow_val2_mul_oddPart (g^[K] n)).symm
    have hu0_ge3 : 3 ≤ u0 := by omega
    have hsv1 : stepVal u0 = 1 := (stepVal_eq_one_iff_four_dvd_totient hu0_odd hu0_ge3).mpr h4phi
    have hl1 : val2 (g^[K + 1] n) = l := by
      have hvg := val2_g_even (by omega) hstK.1
      have hrew : g (g^[K] n) = g^[K + 1] n := (Function.iterate_succ_apply' g K n).symm
      rw [hrew] at hvg
      change val2 (g^[K + 1] n) + 1 = l + stepVal u0 at hvg
      rw [hsv1] at hvg
      omega
    have hgK1 : g^[K + 1] n = 2 ^ l * p := by
      have := (two_pow_val2_mul_oddPart (g^[K + 1] n)).symm
      rw [hl1, hlast] at this
      exact this
    exact ⟨K, l, p, u0, hl, hpp, hmod8, hu0_odd, hnot3, hK, hgK, hgK1, h4M1, h3phi, h2phi,
      hcop, hsf, hcyc⟩

-- ============================================================================
-- Exact Squarefree Prime-List Decomposition & Complete Classification for ω(M) ≤ 4
-- ============================================================================

lemma squarefree_factorization_eq_one {M p : ℕ} (hsf : Squarefree M) (hp : p ∈ M.primeFactors) :
    M.factorization p = 1 := by
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hM0 : M ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hge1 : 1 ≤ M.factorization p := by
    have hne : M.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
    omega
  have hlt2 : ¬ (2 ≤ M.factorization p) := by
    intro h2
    have hd : p ^ 2 ∣ M := (hpp.pow_dvd_iff_le_factorization hM0).mpr h2
    have hsq : p * p ∣ M := by simpa [sq] using hd
    exact (Nat.squarefree_iff_prime_squarefree.mp hsf) p hpp hsq
  omega

lemma squarefree_prod_primeFactors {M : ℕ} (hM : 0 < M) (hsf : Squarefree M) :
    ∏ q ∈ M.primeFactors, q = M := by
  have hprod := Nat.prod_factorization_pow_eq_self (ne_of_gt hM)
  rw [Finsupp.prod, Nat.support_factorization] at hprod
  have hcongr : ∏ q ∈ M.primeFactors, q ^ (M.factorization q) = ∏ q ∈ M.primeFactors, q := by
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [squarefree_factorization_eq_one hsf hq, pow_one]
  rw [← hcongr]
  exact hprod

lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    Nat.totient (∏ q ∈ S, q) = ∏ q ∈ S, (q - 1) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p s hps ih =>
    have hpp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : q.Prime := hs_prime q hq
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (Nat.coprime_primes hpp hqp).mpr hne
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
      Nat.totient_prime hpp, ih hs_prime]

lemma squarefree_totient_eq_prod {M : ℕ} (hM : 0 < M) (hsf : Squarefree M) :
    Nat.totient M = ∏ q ∈ M.primeFactors, (q - 1) := by
  conv_lhs => rw [← squarefree_prod_primeFactors hM hsf]
  exact totient_prod_primes fun q hq => (Nat.mem_primeFactors.mp hq).1

lemma prime_ge_five_of_odd_not_three {q M : ℕ} (hodd : Odd M) (h3 : ¬ (3 ∣ M))
    (hq : q ∈ M.primeFactors) : q.Prime ∧ 5 ≤ q := by
  have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
  have hqd : q ∣ M := (Nat.mem_primeFactors.mp hq).2.1
  have hq2 : q ≠ 2 := by intro h2; subst h2; rcases hodd with ⟨t, rfl⟩; omega
  have hq3 : q ≠ 3 := by intro h3'; subst h3'; exact h3 hqd
  have hq4 : q ≠ 4 := by intro h4; subst h4; exact absurd hqp (by decide)
  have hge2 : 2 ≤ q := hqp.two_le
  exact ⟨hqp, by omega⟩

-- Monotonicity helper: if a ≤ b and 1 ≤ a then (a - 1) * b ≤ a * (b - 1)
lemma pred_mul_le_mul_pred {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a - 1) * b ≤ a * (b - 1) := by
  zify [ha, show 1 ≤ b by omega]
  nlinarith

-- Next-prime lower bounds for primes
lemma prime_ge_11_of_gt_7 {q : ℕ} (hq : q.Prime) (hgt : 7 < q) : 11 ≤ q := by
  by_contra hlt
  have hle : q ≤ 10 := by omega
  interval_cases q <;> exact absurd hq (by decide)

lemma prime_ge_13_of_gt_11 {q : ℕ} (hq : q.Prime) (hgt : 11 < q) : 13 ≤ q := by
  by_contra hlt
  have h12 : q = 12 := by omega
  subst h12; exact absurd hq (by decide)

lemma prime_ge_17_of_gt_13 {q : ℕ} (hq : q.Prime) (hgt : 13 < q) : 17 ≤ q := by
  by_contra hlt
  have hle : q ≤ 16 := by omega
  interval_cases q <;> exact absurd hq (by decide)

lemma prime_ge_19_of_gt_17 {q : ℕ} (hq : q.Prime) (hgt : 17 < q) : 19 ≤ q := by
  by_contra hlt
  have h18 : q = 18 := by omega
  subst h18; exact absurd hq (by decide)

lemma prime_ge_23_of_gt_19 {q : ℕ} (hq : q.Prime) (hgt : 19 < q) : 23 ≤ q := by
  by_contra hlt
  have hle : q ≤ 22 := by omega
  interval_cases q <;> exact absurd hq (by decide)

lemma list_map_prod_sort_eq (s : Finset ℕ) (f : ℕ → ℕ) :
    ((s.sort (· ≤ ·)).map f).prod = ∏ q ∈ s, f q := by
  change ((s.sort (· ≤ ·)).map f).prod = (s.val.map f).prod
  rw [← Finset.sort_eq s (· ≤ ·), Multiset.map_coe, Multiset.prod_coe]

lemma list_prod_sort_eq (s : Finset ℕ) :
    (s.sort (· ≤ ·)).prod = ∏ q ∈ s, q := by
  simpa using list_map_prod_sort_eq s id

private lemma dvd_1261_le_35 (d : ℕ) (h1 : 1 ≤ d) (h35 : d ≤ 35) (hd : d ∣ 1261) :
    d = 1 ∨ d = 13 := by
  revert d
  decide

private lemma odd_r2_card4 {q₁ q₂ q₃ q₄ : ℕ}
    (hp1 : q₁.Prime) (hp2 : q₂.Prime) (hp3 : q₃.Prime) (hp4 : q₄.Prime)
    (hge1 : 5 ≤ q₁) (hlt12 : q₁ < q₂) (hlt23 : q₂ < q₃) (hlt34 : q₃ < q₄)
    (hcyc12 : ¬ (q₁ ∣ q₂ - 1))
    (heqL : 3 * ((q₁ - 1) * ((q₂ - 1) * ((q₃ - 1) * (q₄ - 1)))) =
      2 * (q₁ * (q₂ * (q₃ * q₄)) + 1)) :
    q₁ * (q₂ * (q₃ * q₄)) = 1679615 := by
  -- Step 1: q₁ = 5
  have hq1_eq5 : q₁ = 5 := by
    by_contra hne5
    have hge7 : 7 ≤ q₁ := by
      have h6 : q₁ ≠ 6 := by intro h6; subst h6; exact absurd hp1 (by decide)
      omega
    have hq2_11 : 11 ≤ q₂ := prime_ge_11_of_gt_7 hp2 (by omega)
    have hq3_13 : 13 ≤ q₃ := prime_ge_13_of_gt_11 hp3 (by omega)
    have hq4_17 : 17 ≤ q₄ := prime_ge_17_of_gt_13 hp4 (by omega)
    have hm1 : 6 * q₁ ≤ 7 * (q₁ - 1) := pred_mul_le_mul_pred (by decide) hge7
    have hm2 : 10 * q₂ ≤ 11 * (q₂ - 1) := pred_mul_le_mul_pred (by decide) hq2_11
    have hm3 : 12 * q₃ ≤ 13 * (q₃ - 1) := pred_mul_le_mul_pred (by decide) hq3_13
    have hm4 : 16 * q₄ ≤ 17 * (q₄ - 1) := pred_mul_le_mul_pred (by decide) hq4_17
    have hmul : (6 * q₁) * (10 * q₂) * (12 * q₃) * (16 * q₄) ≤
        (7 * (q₁ - 1)) * (11 * (q₂ - 1)) * (13 * (q₃ - 1)) * (17 * (q₄ - 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm1 hm2) hm3) hm4
    have hprod_ge : 7 * 11 * 13 * 17 ≤ q₁ * q₂ * q₃ * q₄ :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hge7 hq2_11) hq3_13) hq4_17
    have hP : 17017 * (3 * ((q₁ - 1) * ((q₂ - 1) * ((q₃ - 1) * (q₄ - 1))))) =
        17017 * (2 * (q₁ * (q₂ * (q₃ * q₄)) + 1)) := congrArg (17017 * ·) heqL
    have hmul' : 34560 * (q₁ * (q₂ * (q₃ * q₄))) ≤
        17017 * (3 * ((q₁ - 1) * ((q₂ - 1) * ((q₃ - 1) * (q₄ - 1))))) := by
      linarith
    linarith
  subst hq1_eq5
  -- Step 2: q₂ < 17
  have hq2_lt17 : q₂ < 17 := by
    by_contra hge17
    push Not at hge17
    have hq3_19 : 19 ≤ q₃ := prime_ge_19_of_gt_17 hp3 (by omega)
    have hq4_23 : 23 ≤ q₄ := prime_ge_23_of_gt_19 hp4 (by omega)
    have hm2 : 16 * q₂ ≤ 17 * (q₂ - 1) := pred_mul_le_mul_pred (by decide) hge17
    have hm3 : 18 * q₃ ≤ 19 * (q₃ - 1) := pred_mul_le_mul_pred (by decide) hq3_19
    have hm4 : 22 * q₄ ≤ 23 * (q₄ - 1) := pred_mul_le_mul_pred (by decide) hq4_23
    have hmul : (16 * q₂) * (18 * q₃) * (22 * q₄) ≤
        (17 * (q₂ - 1)) * (19 * (q₃ - 1)) * (23 * (q₄ - 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul hm2 hm3) hm4
    have hprod_ge : 17 * 19 * 23 ≤ q₂ * q₃ * q₄ :=
      Nat.mul_le_mul (Nat.mul_le_mul hge17 hq3_19) hq4_23
    have heq5 : 6 * ((q₂ - 1) * ((q₃ - 1) * (q₄ - 1))) = 5 * (q₂ * (q₃ * q₄)) + 1 := by
      linarith
    have hmul' : 38016 * (q₂ * (q₃ * q₄)) ≤
        7429 * (6 * ((q₂ - 1) * ((q₃ - 1) * (q₄ - 1)))) := by
      linarith
    linarith
  -- Step 3: q₂ ∈ {7, 13}
  have hq2_cases : q₂ = 7 ∨ q₂ = 13 := by
    have h6 : 6 ≤ q₂ := by omega
    have h16 : q₂ ≤ 16 := by omega
    interval_cases q₂ <;> first
      | (left; rfl) | (right; rfl)
      | exact absurd hp2 (by decide)
      | exact absurd (by decide : 5 ∣ 11 - 1) hcyc12
  rcases hq2_cases with rfl | rfl
  · -- Subcase q₂ = 7: (q₃ - 36) * (q₄ - 36) = 1261
    have heq7 : 36 * ((q₃ - 1) * (q₄ - 1)) = 35 * (q₃ * q₄) + 1 := by linarith
    have hq3_gt36 : 36 < q₃ := by
      zify [show 1 ≤ q₃ by omega, show 1 ≤ q₄ by omega] at heq7
      nlinarith
    have hfac : (q₃ - 36) * (q₄ - 36) = 1261 := by
      zify [show 1 ≤ q₃ by omega, show 1 ≤ q₄ by omega,
            show 36 ≤ q₃ by omega, show 36 ≤ q₄ by omega] at heq7 ⊢
      linarith
    have hsq : (q₃ - 36) * (q₃ - 36) < 1261 := by
      have hlt : q₃ - 36 < q₄ - 36 := by omega
      nlinarith
    have hle35 : q₃ - 36 ≤ 35 := by nlinarith
    have hd1261 : q₃ - 36 ∣ 1261 := ⟨q₄ - 36, hfac.symm⟩
    rcases dvd_1261_le_35 (q₃ - 36) (by omega) hle35 hd1261 with h1 | h13
    · have hq3 : q₃ = 37 := by omega
      have hq4 : q₄ = 1297 := by rw [h1] at hfac; omega
      rw [hq3, hq4]
    · exfalso
      have hq3 : q₃ = 49 := by omega
      rw [hq3] at hp3
      exact absurd hp3 (by decide)
  · -- Subcase q₂ = 13: (7 * q₃ - 72) * (7 * q₄ - 72) = 4687
    exfalso
    have heq13 : 72 * ((q₃ - 1) * (q₄ - 1)) = 65 * (q₃ * q₄) + 1 := by linarith
    have hq3_ge17 : 17 ≤ q₃ := prime_ge_17_of_gt_13 hp3 hlt23
    have hfac : (7 * q₃ - 72) * (7 * q₄ - 72) = 4687 := by
      zify [show 1 ≤ q₃ by omega, show 1 ≤ q₄ by omega,
            show 72 ≤ 7 * q₃ by omega, show 72 ≤ 7 * q₄ by omega] at heq13 ⊢
      linarith
    have hsq : (7 * q₃ - 72) * (7 * q₃ - 72) < 4687 := by
      have hlt : 7 * q₃ - 72 < 7 * q₄ - 72 := by omega
      nlinarith
    have hq3_le20 : q₃ ≤ 20 := by
      by_contra hgt
      have : 75 ≤ 7 * q₃ - 72 := by omega
      nlinarith
    have hd4687 : 7 * q₃ - 72 ∣ 4687 := ⟨7 * q₄ - 72, hfac.symm⟩
    interval_cases q₃
    · exact absurd hd4687 (by decide)
    · exact absurd hp3 (by decide)
    · exact absurd hd4687 (by decide)
    · exact absurd hp3 (by decide)

/-- Complete classification of odd solutions to `3 * φ M = 2 * (M + 1)` with `ω(M) ≤ 4`:
the ONLY solutions are `M ∈ {5, 35, 1295, 1679615}`. -/
theorem odd_r2_eq_card_le_four {M : ℕ} (hodd : Odd M)
    (heq : 3 * Nat.totient M = 2 * (M + 1)) (hcard : M.primeFactors.card ≤ 4) :
    M ∈ ({5, 35, 1295, 1679615} : Finset ℕ) := by
  have hMpos : 0 < M := by rcases hodd with ⟨t, rfl⟩; omega
  have hnot3 : ¬ (3 ∣ M) := by omega
  have hcop : Nat.Coprime M (Nat.totient M) := odd_r2_eq_coprime_totient hodd heq
  have hsf : Squarefree M := coprime_totient_imp_squarefree hMpos hcop
  have hprodM : ∏ q ∈ M.primeFactors, q = M := squarefree_prod_primeFactors hMpos hsf
  have hphiM : Nat.totient M = ∏ q ∈ M.primeFactors, (q - 1) := squarefree_totient_eq_prod hMpos hsf
  let L := M.primeFactors.sort (· ≤ ·)
  have hL_len : L.length = M.primeFactors.card := Finset.length_sort _
  have hL_mem : ∀ q, q ∈ L ↔ q ∈ M.primeFactors := fun q => Finset.mem_sort (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) := by
    have hnd := M.primeFactors.sort_nodup (· ≤ ·)
    have hle := M.primeFactors.pairwise_sort (· ≤ ·)
    exact (List.pairwise_and_iff.mpr ⟨hle, hnd⟩).imp fun h => lt_of_le_of_ne h.1 h.2
  have hL_prod : L.prod = M := by
    rw [← hprodM]
    exact list_prod_sort_eq M.primeFactors
  have hL_phi : (L.map (· - 1)).prod = Nat.totient M := by
    rw [hphiM]
    exact list_map_prod_sort_eq M.primeFactors (· - 1)
  have hL_p5 : ∀ q ∈ L, q.Prime ∧ 5 ≤ q := fun q hq =>
    prime_ge_five_of_odd_not_three hodd hnot3 ((hL_mem q).mp hq)
  have hL_cyc : ∀ q₁ ∈ L, ∀ q₂ ∈ L, ¬ (q₁ ∣ q₂ - 1) := fun q₁ h1 q₂ h2 =>
    coprime_totient_imp_not_dvd_pred hcop ((hL_mem q₁).mp h1) ((hL_mem q₂).mp h2)
  have heqL : 3 * (L.map (· - 1)).prod = 2 * (L.prod + 1) := by
    rw [hL_phi, hL_prod]; exact heq
  match L with
  | [] =>
    simp at heqL
  | [q₁] =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at heqL hL_prod
    have h5 := (hL_p5 q₁ (by simp)).2
    have hq1 : q₁ = 5 := by omega
    rw [← hL_prod, hq1]; simp
  | [q₁, q₂] =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at heqL hL_prod
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true] at hL_lt
    have ⟨_, hge1⟩ := hL_p5 q₁ (by simp)
    have ⟨_, hge2⟩ := hL_p5 q₂ (by simp)
    have hq12 : q₁ < q₂ := hL_lt.1 q₂ rfl
    have hq1_eq5 : q₁ = 5 := by
      zify [show 1 ≤ q₁ by omega, show 1 ≤ q₂ by omega] at heqL
      nlinarith
    have hq2_eq7 : q₂ = 7 := by
      subst hq1_eq5
      zify [show 1 ≤ q₂ by omega] at heqL
      linarith
    rw [← hL_prod, hq1_eq5, hq2_eq7]; simp
  | [q₁, q₂, q₃] =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at heqL hL_prod
    have hlt12 : q₁ < q₂ := by
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hL_lt
      exact hL_lt.1.1
    have hlt23 : q₂ < q₃ := by
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hL_lt
      exact hL_lt.2.1.1
    have ⟨hp1, hge1⟩ := hL_p5 q₁ (by simp)
    have ⟨hp2, hge2⟩ := hL_p5 q₂ (by simp)
    have ⟨hp3, hge3⟩ := hL_p5 q₃ (by simp)
    have hq1_eq5 : q₁ = 5 := by
      by_contra hne5
      have hge7 : 7 ≤ q₁ := by
        have h6 : q₁ ≠ 6 := by intro h6; subst h6; exact absurd hp1 (by decide)
        omega
      have hq2_11 : 11 ≤ q₂ := prime_ge_11_of_gt_7 hp2 (by omega)
      have hq3_13 : 13 ≤ q₃ := prime_ge_13_of_gt_11 hp3 (by omega)
      have hm1 : 6 * q₁ ≤ 7 * (q₁ - 1) := pred_mul_le_mul_pred (by decide) hge7
      have hm2 : 10 * q₂ ≤ 11 * (q₂ - 1) := pred_mul_le_mul_pred (by decide) hq2_11
      have hm3 : 12 * q₃ ≤ 13 * (q₃ - 1) := pred_mul_le_mul_pred (by decide) hq3_13
      have hmul : (6 * q₁) * (10 * q₂) * (12 * q₃) ≤
          (7 * (q₁ - 1)) * (11 * (q₂ - 1)) * (13 * (q₃ - 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hm1 hm2) hm3
      have hprod_ge : 7 * 11 * 13 ≤ q₁ * q₂ * q₃ :=
        Nat.mul_le_mul (Nat.mul_le_mul hge7 hq2_11) hq3_13
      nlinarith
    subst hq1_eq5
    have hq2_ge7 : 7 ≤ q₂ := by
      have h6 : q₂ ≠ 6 := by intro h6; subst h6; exact absurd hp2 (by decide)
      omega
    have hfac : (q₂ - 6) * (q₃ - 6) = 31 := by
      zify [show 1 ≤ q₂ by omega, show 1 ≤ q₃ by omega,
            show 6 ≤ q₂ by omega, show 6 ≤ q₃ by omega] at heqL ⊢
      linarith
    have hd31 : q₂ - 6 ∣ 31 := ⟨q₃ - 6, hfac.symm⟩
    have h31p : Nat.Prime 31 := by decide
    have hcases : q₂ - 6 = 1 ∨ q₂ - 6 = 31 := (Nat.dvd_prime h31p).mp hd31
    rcases hcases with h1 | h31
    · have hq2 : q₂ = 7 := by omega
      have hq3 : q₃ = 37 := by rw [h1] at hfac; omega
      rw [← hL_prod, hq2, hq3]; simp
    · rw [h31] at hfac
      omega
  | [q₁, q₂, q₃, q₄] =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at heqL hL_prod
    have hlt12 : q₁ < q₂ := by
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hL_lt
      exact hL_lt.1.1
    have hlt23 : q₂ < q₃ := by
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hL_lt
      exact hL_lt.2.1.1
    have hlt34 : q₃ < q₄ := by
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hL_lt
      exact hL_lt.2.2.1.1
    have ⟨hp1, hge1⟩ := hL_p5 q₁ (by simp)
    have ⟨hp2, _⟩ := hL_p5 q₂ (by simp)
    have ⟨hp3, _⟩ := hL_p5 q₃ (by simp)
    have ⟨hp4, _⟩ := hL_p5 q₄ (by simp)
    have hcyc12 : ¬ (q₁ ∣ q₂ - 1) := hL_cyc q₁ (by simp) q₂ (by simp)
    have hval := odd_r2_card4 hp1 hp2 hp3 hp4 hge1 hlt12 hlt23 hlt34 hcyc12 heqL
    rw [← hL_prod, hval]; simp
  | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hL_len
    omega

/-- **Complete `r = 2` Classification for `ω(oddPart) ≤ 4`:**
Every `r = 2` eventual doubling solution whose eventual odd parts have at most 4 distinct
prime factors (including all primes, prime powers, semiprimes, 3-prime-factor, and
4-prime-factor numbers!) enters Cambie's family `{2, 3, 5, 7, 35, 47}`. -/
theorem r2_classification_primeFactors_le_four {n : ℕ} (h : IsEventualDoubling n 2)
    (hcard : ∀ᶠ k in atTop, (oddPart (g^[k] n)).primeFactors.card ≤ 4) :
    ∃ j l, 1 ≤ l ∧ ∃ q ∈ ({2, 3, 5, 7, 35, 47} : Finset ℕ), g^[j] n = 2 ^ l * q := by
  rcases r2_prime_and_cyclic_structure h with ⟨j, l, hl, h2 | h3⟩ |
      ⟨K, l, p, M, hl, hpp, hmod8, hoddM, _, hK, hgK, hgK1, h4M1, h3phi, _, _, _, _⟩
  · exact ⟨j, l, hl, 2, by simp, h2⟩
  · exact ⟨j, l, hl, 3, by simp, h3⟩
  · rw [Filter.eventually_atTop] at hcard
    obtain ⟨K0, hK0⟩ := hcard
    -- Pick a step K + 2 * t ≥ K0 whose odd part is still M
    let t := K0
    have hstep_eq : g^[K + 2 * t] n = 2 ^ t * g^[K] n := by
      clear hK0
      induction t with
      | zero => simp
      | succ m ih =>
        have hrew : K + 2 * (m + 1) = (K + 2 * m) + 2 := by omega
        rw [hrew, hK (K + 2 * m) (by omega), ih, pow_succ']
        ring
    have hodd_t : oddPart (g^[K + 2 * t] n) = M := by
      rw [hstep_eq, hgK, ← mul_assoc, ← pow_add, oddPart_two_pow_mul hoddM]
    have hMcard : M.primeFactors.card ≤ 4 := by
      rw [← hodd_t]
      exact hK0 (K + 2 * t) (by omega)
    have hMmem : M ∈ ({5, 35, 1295, 1679615} : Finset ℕ) :=
      odd_r2_eq_card_le_four hoddM h3phi hMcard
    fin_cases hMmem
    · exact ⟨K, l, hl, 5, by simp, hgK⟩
    · exact ⟨K, l, hl, 35, by simp, hgK⟩
    · exfalso
      have hp1727 : p = 1727 := by omega
      rw [hp1727] at hpp
      have hcomp : ¬ Nat.Prime (11 * 157) := Nat.not_prime_mul (by decide) (by decide)
      exact hcomp (by simpa using hpp)
    · exfalso
      have hp2239487 : p = 2239487 := by omega
      rw [hp2239487] at hpp
      have hcomp : ¬ Nat.Prime (23 * 97369) := Nat.not_prime_mul (by decide) (by decide)
      exact hcomp (by simpa using hpp)

/-- Corollary: Every `r = 2` solution whose eventual odd parts are prime powers or semiprimes
(in particular whenever `ω(oddPart) ≤ 2`) enters Cambie's family `{2, 3, 5, 7, 35, 47}`. -/
theorem r2_classification_prime_powers_and_semiprimes {n : ℕ} (h : IsEventualDoubling n 2)
    (hcard : ∀ᶠ k in atTop, (oddPart (g^[k] n)).primeFactors.card ≤ 2) :
    ∃ j l, 1 ≤ l ∧ ∃ q ∈ ({2, 3, 5, 7, 35, 47} : Finset ℕ), g^[j] n = 2 ^ l * q :=
  r2_classification_primeFactors_le_four h (hcard.mono fun _ hk => le_trans hk (by decide))

end Erdos411
