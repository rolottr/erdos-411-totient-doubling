import Erdos411.PeriodTwo

namespace Erdos411

open Filter Nat

-- ============================================================================
-- Pure-ℕ Totient Product & Primorial Lower Bound Machinery
-- ============================================================================

/-- Pure-ℕ totient product formula: for `n > 0`,
`φ n * ∏ q ∈ n.primeFactors, q = n * ∏ q ∈ n.primeFactors, (q - 1)`. -/
theorem totient_mul_prod_primeFactors {n : ℕ} (hn : 0 < n) :
    Nat.totient n * ∏ q ∈ n.primeFactors, q = n * ∏ q ∈ n.primeFactors, (q - 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp
    have hne : n.primeFactors.Nonempty := by
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn1
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
    obtain ⟨p, hp⟩ := hne
    have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
    set a := n.factorization p
    have ha : 1 ≤ a := by
      have hne0 : n.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
      omega
    set m := n / p ^ a
    have hdecomp : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hm_pos : 0 < m := Nat.ordCompl_pos p (by omega)
    have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hpp.one_lt (by omega)
    have hm_lt : m < n := by
      have : 1 * m < p ^ a * m := Nat.mul_lt_mul_of_pos_right hpa_gt1 hm_pos
      omega
    have hcop : Nat.Coprime (p ^ a) m := (Nat.coprime_ordCompl hpp (by omega)).pow_left a
    have hndp_m : ¬ (p ∣ m) := Nat.not_dvd_ordCompl hpp (by omega)
    have hp_not_m : p ∉ m.primeFactors := fun h => hndp_m (Nat.mem_primeFactors.mp h).2.1
    have hpf_eq : n.primeFactors = insert p m.primeFactors := by
      rw [← hdecomp, Nat.primeFactors_mul (pow_ne_zero a hpp.ne_zero) (by omega),
        Nat.primeFactors_pow p (by omega), hpp.primeFactors]
      ext q; simp
    have ihm := ih m hm_lt hm_pos
    rw [hpf_eq, Finset.prod_insert hp_not_m, Finset.prod_insert hp_not_m]
    rw [← hdecomp, Nat.totient_mul hcop, Nat.totient_prime_pow hpp ha]
    have hpa_split : p ^ a = p ^ (a - 1) * p := by
      have : a = (a - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    calc
      p ^ (a - 1) * (p - 1) * Nat.totient m * (p * ∏ q ∈ m.primeFactors, q)
        = (p ^ (a - 1) * p) * (p - 1) * (Nat.totient m * ∏ q ∈ m.primeFactors, q) := by ring
      _ = p ^ a * (p - 1) * (m * ∏ q ∈ m.primeFactors, (q - 1)) := by rw [← hpa_split, ihm]
      _ = p ^ a * m * ((p - 1) * ∏ q ∈ m.primeFactors, (q - 1)) := by ring

/-- Pointwise dominance for a sorted list of elements of `P` over an initial segment `L` of `P`. -/
lemma sorted_initial_segment_dominance {P : ℕ → Prop} {L S : List ℕ} {q_next : ℕ}
    (hL_lt : L.Pairwise (· < ·))
    (hL_lt_next : ∀ x ∈ L, x < q_next)
    (hL_init : ∀ x, P x → x < q_next → x ∈ L)
    (hS_lt : S.Pairwise (· < ·))
    (hS_P : ∀ x ∈ S, P x) :
    (∀ i (hiS : i < S.length) (hiL : i < L.length), L[i] ≤ S[i]) ∧
    (∀ (hgt : L.length < S.length), q_next ≤ S[L.length]) := by
  have hL_mono : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hL_lt i j hi hj hij
  have hS_mono : ∀ i j (hi : i < S.length) (hj : j < S.length), i < j → S[i] < S[j] :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hS_lt i j hi hj hij
  have hS_nd : S.Nodup := hS_lt.imp (fun h => ne_of_lt h)
  constructor
  · intro i hiS hiL
    by_contra hlt
    push Not at hlt
    -- Every element of S.take (i + 1) is ≤ S[i] < L[i] < q_next, hence lies in L.take i!
    let prefS := S.take (i + 1)
    let prefL := L.take i
    have hprefS_nd : prefS.Nodup := hS_nd.sublist (List.take_sublist _ _)
    have hprefS_len : prefS.length = i + 1 := by
      simp [prefS, Nat.min_eq_left (by omega : i + 1 ≤ S.length)]
    have hprefL_len : prefL.length = i := by
      simp [prefL, Nat.min_eq_left (by omega : i ≤ L.length)]
    have hsub : prefS.toFinset ⊆ prefL.toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      obtain ⟨j, hj_len, rfl⟩ := List.mem_iff_getElem.mp hx
      have hj_lt : j < i + 1 := by simpa [hprefS_len] using hj_len
      have hj_S : j < S.length := by omega
      have heq_get : prefS[j] = S[j] := List.getElem_take
      rw [heq_get]
      have hxP : P S[j] := hS_P _ (List.getElem_mem hj_S)
      have hx_le : S[j] ≤ S[i] := by
        by_cases hje : j = i
        · subst hje; exact le_rfl
        · exact le_of_lt (hS_mono j i hj_S hiS (by omega))
      have hLi_lt : L[i] < q_next := hL_lt_next _ (List.getElem_mem hiL)
      have hx_in_L : S[j] ∈ L := hL_init _ hxP (lt_trans (lt_of_le_of_lt hx_le hlt) hLi_lt)
      obtain ⟨m, hm_len, hm_eq⟩ := List.mem_iff_getElem.mp hx_in_L
      have hm_lt_i : m < i := by
        by_contra hm_ge
        push Not at hm_ge
        have hLi_le_Lm : L[i] ≤ L[m] := by
          by_cases hme : i = m
          · subst hme; exact le_rfl
          · exact le_of_lt (hL_mono i m hiL hm_len (by omega))
        rw [hm_eq] at hLi_le_Lm
        omega
      have hm_prefL : m < prefL.length := by omega
      have : prefL[m] = S[j] := by rw [List.getElem_take, hm_eq]
      rw [← this]
      exact List.getElem_mem hm_prefL
    have hcard_le : prefS.toFinset.card ≤ prefL.toFinset.card := Finset.card_le_card hsub
    have hcard_S : prefS.toFinset.card = i + 1 := by
      rw [List.toFinset_card_of_nodup hprefS_nd, hprefS_len]
    have hcard_L : prefL.toFinset.card ≤ i := by
      calc prefL.toFinset.card ≤ prefL.length := List.toFinset_card_le prefL
        _ = i := hprefL_len
    omega
  · intro hgt
    by_contra hlt
    push Not at hlt
    let pref := S.take (L.length + 1)
    have hpref_nd : pref.Nodup := hS_nd.sublist (List.take_sublist _ _)
    have hpref_len : pref.length = L.length + 1 := by
      simp [pref, Nat.min_eq_left (by omega : L.length + 1 ≤ S.length)]
    have hsub : pref.toFinset ⊆ L.toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      obtain ⟨j, hj_len, rfl⟩ := List.mem_iff_getElem.mp hx
      have hj_lt : j < L.length + 1 := by simpa [hpref_len] using hj_len
      have hj_S : j < S.length := by omega
      have heq_get : pref[j] = S[j] := List.getElem_take
      rw [heq_get]
      have hxP : P S[j] := hS_P _ (List.getElem_mem hj_S)
      have hx_le : S[j] ≤ S[L.length] := by
        by_cases hje : j = L.length
        · subst hje; exact le_rfl
        · exact le_of_lt (hS_mono j L.length hj_S hgt (by omega))
      exact hL_init _ hxP (lt_of_le_of_lt hx_le hlt)
    have hcard_le : pref.toFinset.card ≤ L.toFinset.card := Finset.card_le_card hsub
    have hcard_pref : pref.toFinset.card = pref.length := List.toFinset_card_of_nodup hpref_nd
    have hcard_L : L.toFinset.card ≤ L.length := List.toFinset_card_le L
    omega

lemma list_prod_pred_le_prod (L : List ℕ) : (L.map (· - 1)).prod ≤ L.prod := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.sub_le a 1) ih

lemma list_prod_pred_ratio_le {L S : List ℕ}
    (hlen : S.length ≤ L.length)
    (hL_ge1 : ∀ x ∈ L, 1 ≤ x)
    (hdom : ∀ i (hiS : i < S.length) (hiL : i < L.length), L[i] ≤ S[i]) :
    (L.map (· - 1)).prod * S.prod ≤ L.prod * (S.map (· - 1)).prod := by
  induction S generalizing L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one]
    exact list_prod_pred_le_prod L
  | cons s S' ih =>
    cases L with
    | nil => simp at hlen
    | cons l L' =>
      simp only [List.map_cons, List.prod_cons]
      have hl1 : 1 ≤ l := hL_ge1 l (by simp)
      have hls : l ≤ s := hdom 0 (by simp) (by simp)
      have hstep : (l - 1) * s ≤ l * (s - 1) := pred_mul_le_mul_pred hl1 hls
      have hih := ih (L := L') (by simpa using hlen)
        (fun x hx => hL_ge1 x (by simp [hx]))
        (fun i hiS hiL => hdom (i + 1) (by simpa using hiS) (by simpa using hiL))
      calc
        (l - 1) * (L'.map (· - 1)).prod * (s * S'.prod)
          = ((l - 1) * s) * ((L'.map (· - 1)).prod * S'.prod) := by ring
        _ ≤ (l * (s - 1)) * (L'.prod * (S'.map (· - 1)).prod) := Nat.mul_le_mul hstep hih
        _ = l * L'.prod * ((s - 1) * (S'.map (· - 1)).prod) := by ring

lemma list_prod_ge_of_pos_tail {S : List ℕ} (hpos : ∀ x ∈ S, 1 ≤ x) : 1 ≤ S.prod := by
  induction S with
  | nil => simp
  | cons a tl ih =>
    simp only [List.prod_cons]
    exact Nat.mul_le_mul (hpos a (by simp)) (ih (fun x hx => hpos x (by simp [hx])))

lemma list_prod_ge_of_dominance {L S : List ℕ} {q_next : ℕ}
    (hgt : L.length < S.length)
    (hS_pos : ∀ x ∈ S, 1 ≤ x)
    (hdom : ∀ i (hiS : i < S.length) (hiL : i < L.length), L[i] ≤ S[i])
    (hlast : q_next ≤ S[L.length]) :
    L.prod * q_next ≤ S.prod := by
  induction L generalizing S with
  | nil =>
    cases S with
    | nil => simp at hgt
    | cons s S' =>
      simp only [List.prod_nil, one_mul, List.prod_cons]
      have hs : q_next ≤ s := by simpa using hlast
      have htail : 1 ≤ S'.prod := list_prod_ge_of_pos_tail (fun x hx => hS_pos x (by simp [hx]))
      calc q_next = q_next * 1 := (mul_one _).symm
        _ ≤ s * S'.prod := Nat.mul_le_mul hs htail
  | cons l L' ih =>
    cases S with
    | nil => simp at hgt
    | cons s S' =>
      simp only [List.prod_cons]
      have hls : l ≤ s := hdom 0 (by simp) (by simp)
      have hih := ih (S := S') (by simpa using hgt)
        (fun x hx => hS_pos x (by simp [hx]))
        (fun i hiS hiL => hdom (i + 1) (by simpa using hiS) (by simpa using hiL))
        (by simpa using hlast)
      calc l * L'.prod * q_next = l * (L'.prod * q_next) := by ring
        _ ≤ s * S'.prod := Nat.mul_le_mul hls hih

lemma prod_primeFactors_le_self {n : ℕ} (hn : 0 < n) : ∏ q ∈ n.primeFactors, q ≤ n := by
  have hdvd : ∏ q ∈ n.primeFactors, q ∣ n := Nat.prod_primeFactors_dvd n
  exact Nat.le_of_dvd hn hdvd

/-- **Master Primorial Totient Lower Bound Theorem (pure `ℕ`):**
If `L` is the strictly increasing initial segment of primes satisfying `P` below `q_next`,
and every prime factor of `n > 0` satisfies `P`, and `n < L.prod * q_next`, then
`(L.map (· - 1)).prod * n ≤ L.prod * φ n`. -/
theorem primorial_totient_lower_bound {P : ℕ → Prop} {L : List ℕ} {q_next n : ℕ}
    (hL_lt : L.Pairwise (· < ·))
    (hL_ge1 : ∀ x ∈ L, 1 ≤ x)
    (hL_lt_next : ∀ x ∈ L, x < q_next)
    (hL_init : ∀ x, P x → x < q_next → x ∈ L)
    (hn_pos : 0 < n)
    (hn_P : ∀ q ∈ n.primeFactors, P q)
    (hn_lt : n < L.prod * q_next) :
    (L.map (· - 1)).prod * n ≤ L.prod * Nat.totient n := by
  let S := n.primeFactors.sort (· ≤ ·)
  have hS_mem : ∀ q, q ∈ S ↔ q ∈ n.primeFactors := fun q => Finset.mem_sort (· ≤ ·)
  have hS_lt : S.Pairwise (· < ·) := by
    have hnd := n.primeFactors.sort_nodup (· ≤ ·)
    have hle := n.primeFactors.pairwise_sort (· ≤ ·)
    exact (List.pairwise_and_iff.mpr ⟨hle, hnd⟩).imp fun h => lt_of_le_of_ne h.1 h.2
  have hS_P : ∀ x ∈ S, P x := fun x hx => hn_P x ((hS_mem x).mp hx)
  have hS_pos : ∀ x ∈ S, 1 ≤ x := fun x hx =>
    ((Nat.mem_primeFactors.mp ((hS_mem x).mp hx)).1).one_le
  have hS_prod : S.prod = ∏ q ∈ n.primeFactors, q := list_prod_sort_eq n.primeFactors
  have hS_phi_prod : (S.map (· - 1)).prod = ∏ q ∈ n.primeFactors, (q - 1) :=
    list_map_prod_sort_eq n.primeFactors (· - 1)
  have ⟨hdom, hlast⟩ := sorted_initial_segment_dominance hL_lt hL_lt_next hL_init hS_lt hS_P
  -- Show S.length ≤ L.length (else L.prod * q_next ≤ S.prod ≤ n, contradicting hn_lt!)
  have hlen : S.length ≤ L.length := by
    by_contra hgt
    push Not at hgt
    have hge := list_prod_ge_of_dominance hgt hS_pos hdom (hlast hgt)
    have hle_n : S.prod ≤ n := by rw [hS_prod]; exact prod_primeFactors_le_self hn_pos
    omega
  have hratio := list_prod_pred_ratio_le hlen hL_ge1 hdom
  have htot := totient_mul_prod_primeFactors hn_pos
  rw [← hS_prod, ← hS_phi_prod] at htot
  have hS_prod_pos : 0 < S.prod := list_prod_ge_of_pos_tail hS_pos
  -- Multiply hratio by n, substitute n * (S.map (· - 1)).prod = φ n * S.prod, cancel S.prod
  have hmul : (L.map (· - 1)).prod * n * S.prod ≤ L.prod * Nat.totient n * S.prod := by
    calc
      (L.map (· - 1)).prod * n * S.prod
        = ((L.map (· - 1)).prod * S.prod) * n := by ring
      _ ≤ (L.prod * (S.map (· - 1)).prod) * n := Nat.mul_le_mul_right n hratio
      _ = L.prod * (n * (S.map (· - 1)).prod) := by ring
      _ = L.prod * (Nat.totient n * S.prod) := by rw [← htot]
      _ = L.prod * Nat.totient n * S.prod := by ring
  exact Nat.le_of_mul_le_mul_right hmul hS_prod_pos

-- ============================================================================
-- Prime-Power Totient Scaling & 3-adic Dichotomy
-- ============================================================================

/-- Exponent-independent totient scaling: for any prime `p`, `k : ℕ`, `m : ℕ`,
`(p - 1) * p ^ k * φ m ≤ p * φ (p ^ k * m)`. -/
theorem totient_mul_prime_pow_ge {p : ℕ} (hp : p.Prime) (k m : ℕ) :
    (p - 1) * p ^ k * Nat.totient m ≤ p * Nat.totient (p ^ k * m) := by
  cases k with
  | zero =>
    simp only [pow_zero, mul_one, one_mul]
    exact Nat.mul_le_mul_right _ (Nat.sub_le p 1)
  | succ k' =>
    by_cases hpd : p ∣ m
    · have hpow_tot : ∀ j, Nat.totient (p ^ j * m) = p ^ j * Nat.totient m := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have hd : p ∣ p ^ j * m := dvd_mul_of_dvd_right hpd _
          rw [pow_succ', mul_assoc, Nat.totient_mul_of_prime_of_dvd hp hd, ih]
          ring
      rw [hpow_tot (k' + 1)]
      have hle : p - 1 ≤ p := Nat.sub_le p 1
      calc (p - 1) * p ^ (k' + 1) * Nat.totient m
          ≤ p * p ^ (k' + 1) * Nat.totient m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)
        _ = p * (p ^ (k' + 1) * Nat.totient m) := by ring
    · have hcop : Nat.Coprime (p ^ (k' + 1)) m := (hp.coprime_iff_not_dvd.mpr hpd).pow_left _
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ hp]
      have hpow : p * p ^ k' = p ^ (k' + 1) := by rw [_root_.pow_succ']
      calc (p - 1) * p ^ (k' + 1) * Nat.totient m
          = (p - 1) * (p * p ^ k') * Nat.totient m := by rw [hpow]
        _ = p * (p ^ k' * (p - 1) * Nat.totient m) := by ring
        _ ≤ p * (p ^ k' * (p - 1) * Nat.totient m) := le_rfl

/-- Transferring a lower bound `a * m ≤ b * φ m` to `p ^ k * m` uniformly for all `p ≥ plo`. -/
theorem scale_totient_bound {p plo k m a b : ℕ} (hp : p.Prime) (hplo1 : 1 ≤ plo) (hplo : plo ≤ p)
    (hm : a * m ≤ b * Nat.totient m) :
    ((plo - 1) * a) * (p ^ k * m) ≤ (plo * b) * Nat.totient (p ^ k * m) := by
  have h1 : (plo - 1) * p ≤ plo * (p - 1) := pred_mul_le_mul_pred hplo1 hplo
  have h2 : (p - 1) * p ^ k * Nat.totient m ≤ p * Nat.totient (p ^ k * m) :=
    totient_mul_prime_pow_ge hp k m
  have hp_pos : 0 < p := hp.pos
  have hmul : ((plo - 1) * a) * (p ^ k * m) * p ≤ (plo * b) * Nat.totient (p ^ k * m) * p := by
    calc
      ((plo - 1) * a) * (p ^ k * m) * p
        = ((plo - 1) * p) * p ^ k * (a * m) := by ring
      _ ≤ (plo * (p - 1)) * p ^ k * (b * Nat.totient m) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right (p ^ k) h1) hm
      _ = plo * b * ((p - 1) * p ^ k * Nat.totient m) := by ring
      _ ≤ plo * b * (p * Nat.totient (p ^ k * m)) := Nat.mul_le_mul_left _ h2
      _ = (plo * b) * Nat.totient (p ^ k * m) * p := by ring
  exact Nat.le_of_mul_le_mul_right hmul hp_pos

/-- **3-adic Dichotomy Lemma:**
If `u₀` is odd, `¬ (3 ∣ u₀)`, `2 * u₁ = 2 * u₀ + φ u₀`, and `3 ∣ u₁`, then `¬ (3 ∣ φ u₀)`
and EVERY prime factor `q ∣ u₀` satisfies `q ≥ 5` and `q % 3 = 2`! -/
theorem three_dvd_next_imp_all_primes_two_mod_three {u₀ u₁ : ℕ}
    (hodd : Odd u₀) (hnot3 : ¬ (3 ∣ u₀))
    (hstep : 2 * u₁ = 2 * u₀ + Nat.totient u₀) (h3u1 : 3 ∣ u₁) :
    ∀ q ∈ u₀.primeFactors, q.Prime ∧ 5 ≤ q ∧ q % 3 = 2 := by
  have hnot3_phi : ¬ (3 ∣ Nat.totient u₀) := by
    intro h3phi
    have h3_2u1 : 3 ∣ 2 * u₁ := dvd_mul_of_dvd_right h3u1 2
    rw [hstep] at h3_2u1
    have h3_2u0 : 3 ∣ 2 * u₀ := (Nat.dvd_add_left h3phi).mp h3_2u1
    rcases Nat.prime_three.dvd_mul.mp h3_2u0 with h32 | h3u0
    · exact absurd h32 (by decide)
    · exact hnot3 h3u0
  intro q hq
  have ⟨hqp, hq5⟩ := prime_ge_five_of_odd_not_three hodd hnot3 hq
  have hqd : q ∣ u₀ := (Nat.mem_primeFactors.mp hq).2.1
  have hq_mod : q % 3 = 2 := by
    have hne0 : q % 3 ≠ 0 := by
      intro h0
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      have h3eq : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp h3q).symm
      omega
    have hne1 : q % 3 ≠ 1 := by
      intro h1
      have h3qm1 : 3 ∣ q - 1 := by omega
      have h3phi : 3 ∣ Nat.totient u₀ := dvd_trans h3qm1 (prime_dvd_imp_pred_dvd_totient hqp hqd)
      exact hnot3_phi h3phi
    omega
  exact ⟨hqp, hq5, hq_mod⟩

/-- **Penultimate-Step Cyclic Constraint (for all `r ≥ 2`):**
At the last increasing step `2 * p^e = 2 * u + φ u`, every common divisor of `u` and `φ u`
divides `p ^ e` (so if `r = 3` and `3 ∣ u₁`, then `3 ∤ φ u₁` too!). -/
theorem penultimate_gcd_dvd_bottleneck {u p e : ℕ} (hodd : Odd u)
    (hstep : 2 * p ^ e = 2 * u + Nat.totient u) :
    Nat.gcd u (Nat.totient u) ∣ p ^ e := by
  set d := Nat.gcd u (Nat.totient u)
  have hd_u : d ∣ u := Nat.gcd_dvd_left _ _
  have hd_phi : d ∣ Nat.totient u := Nat.gcd_dvd_right _ _
  have hd_2pe : d ∣ 2 * p ^ e := by
    rw [hstep]
    exact Nat.dvd_add (dvd_mul_of_dvd_right hd_u 2) hd_phi
  have hcop2 : Nat.Coprime d 2 := by
    refine (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2d => ?_).symm
    have h2u : 2 ∣ u := dvd_trans h2d hd_u
    rcases hodd with ⟨t, rfl⟩
    omega
  exact hcop2.dvd_of_dvd_mul_left hd_2pe

-- ============================================================================
-- Master Two-Step Inequality for r ≥ 3
-- ============================================================================

lemma r_ge_3_two_step_master_ineq {u₀ u₁ u₂ p e a₀ b₀ a₁ b₁ : ℕ}
    (hp : p.Prime) (he : 1 ≤ e)
    (h0 : 4 * u₀ = p ^ (e - 1) * (3 * p - 1))
    (h1 : 2 * u₁ = 2 * u₀ + Nat.totient u₀)
    (h2 : 2 * u₂ = 2 * u₁ + Nat.totient u₁)
    (hle : u₂ ≤ p ^ e)
    (hb0 : a₀ * u₀ ≤ b₀ * Nat.totient u₀)
    (hb1 : a₁ * u₁ ≤ b₁ * Nat.totient u₁) :
    (2 * b₀ + a₀) * (2 * b₁ + a₁) * (3 * p - 1) ≤ 16 * b₀ * b₁ * p := by
  have hs0 : (2 * b₀ + a₀) * u₀ ≤ 2 * b₀ * u₁ := by
    have : 2 * b₀ * u₁ = b₀ * (2 * u₀ + Nat.totient u₀) := by rw [← h1]; ring
    nlinarith
  have hs1 : (2 * b₁ + a₁) * u₁ ≤ 2 * b₁ * u₂ := by
    have : 2 * b₁ * u₂ = b₁ * (2 * u₁ + Nat.totient u₁) := by rw [← h2]; ring
    nlinarith
  have hcomb : (2 * b₀ + a₀) * (2 * b₁ + a₁) * u₀ ≤ 4 * b₀ * b₁ * u₂ := by
    have hm := Nat.mul_le_mul hs0 hs1
    -- Cancel u₁? Better: multiply hs0 by (2*b₁ + a₁) and hs1 by 2*b₀ directly!
    have hA : (2 * b₁ + a₁) * ((2 * b₀ + a₀) * u₀) ≤ (2 * b₁ + a₁) * (2 * b₀ * u₁) :=
      Nat.mul_le_mul_left _ hs0
    have hB : 2 * b₀ * ((2 * b₁ + a₁) * u₁) ≤ 2 * b₀ * (2 * b₁ * u₂) :=
      Nat.mul_le_mul_left _ hs1
    linarith
  have h4 : (2 * b₀ + a₀) * (2 * b₁ + a₁) * (4 * u₀) ≤ 16 * b₀ * b₁ * p ^ e := by
    have hle' : 4 * b₀ * b₁ * u₂ ≤ 4 * b₀ * b₁ * p ^ e := Nat.mul_le_mul_left _ hle
    linarith
  rw [h0] at h4
  have hpe : p ^ e = p ^ (e - 1) * p := by
    have : e = (e - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
  rw [hpe] at h4
  have hpos : 0 < p ^ (e - 1) := pow_pos hp.pos _
  have hrew : p ^ (e - 1) * ((2 * b₀ + a₀) * (2 * b₁ + a₁) * (3 * p - 1)) ≤
      p ^ (e - 1) * (16 * b₀ * b₁ * p) := by linarith
  exact Nat.le_of_mul_le_mul_left hrew hpos

lemma contra_of_master_ineq {p plo a₀ b₀ a₁ b₁ : ℕ}
    (hplo : plo ≤ p) (hplo1 : 1 ≤ plo)
    (hineq : (2 * b₀ + a₀) * (2 * b₁ + a₁) * (3 * p - 1) ≤ 16 * b₀ * b₁ * p)
    (hstrict : 16 * b₀ * b₁ * plo < (2 * b₀ + a₀) * (2 * b₁ + a₁) * (3 * plo - 1)) :
    False := by
  set C := (2 * b₀ + a₀) * (2 * b₁ + a₁)
  set D := 16 * b₀ * b₁
  have h3p : 1 ≤ 3 * plo := by omega
  have h3p' : 1 ≤ 3 * p := by omega
  -- From D * plo < C * (3 * plo - 1), we have D < 3 * C and C < (3 * C - D) * plo ≤ (3 * C - D) * p
  have hDlt : D < 3 * C := by
    by_contra hge
    push Not at hge
    have : C * (3 * plo - 1) ≤ C * (3 * plo) := Nat.mul_le_mul_left C (Nat.sub_le _ _)
    have : 3 * C * plo ≤ D * plo := Nat.mul_le_mul_right plo hge
    linarith
  have hstep1 : C < (3 * C - D) * plo := by
    zify [h3p, show D ≤ 3 * C by omega] at hstrict ⊢
    nlinarith
  have hstep2 : (3 * C - D) * plo ≤ (3 * C - D) * p := Nat.mul_le_mul_left _ hplo
  have hstep3 : D * p < C * (3 * p - 1) := by
    zify [h3p', show D ≤ 3 * C by omega] at hstep1 hstep2 ⊢
    nlinarith
  omega

-- ============================================================================
-- Exact Concrete Prime Lists & Kernel-Verified Primorial Bounds up to 10^60
-- ============================================================================

private def L_ge5_7 : List ℕ := [5, 7, 11, 13, 17, 19, 23]
private def L_odd_13 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
private def L_ge5_34 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151]
private def L_ge5_60 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277, 281, 283, 293]
private def L_2mod3_30 : List ℕ :=
  [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149,
   167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269]
private def L_odd_60 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
   241, 251, 257, 263, 269, 271, 277, 281, 283]

-- Fast non-recursive necessary condition for primality (exact for all x < 19^2 = 361!)
private def isPrimeFast (x : ℕ) : Bool :=
  x == 2 || x == 3 || x == 5 || x == 7 || x == 11 || x == 13 || x == 17 ||
  (19 ≤ x && x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0 &&
   x % 11 != 0 && x % 13 != 0 && x % 17 != 0)

private lemma prime_imp_isPrimeFast {x : ℕ} (hx : x.Prime) : isPrimeFast x = true := by
  by_cases h19 : x < 19
  · interval_cases x <;> first | decide | exact absurd hx (by decide)
  · have hge : 19 ≤ x := by omega
    have hnd : ∀ p : ℕ, p.Prime → p < 19 → x % p ≠ 0 := by
      intro p hp hplt h0
      have hd : p ∣ x := Nat.dvd_of_mod_eq_zero h0
      have heq : p = x := (Nat.prime_dvd_prime_iff_eq hp hx).mp hd
      omega
    have h2 := hnd 2 (by decide) (by decide)
    have h3 := hnd 3 (by decide) (by decide)
    have h5 := hnd 5 (by decide) (by decide)
    have h7 := hnd 7 (by decide) (by decide)
    have h11 := hnd 11 (by decide) (by decide)
    have h13 := hnd 13 (by decide) (by decide)
    have h17 := hnd 17 (by decide) (by decide)
    simp only [isPrimeFast, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq, beq_iff_eq]
    right
    exact ⟨⟨⟨⟨⟨⟨⟨hge, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩

-- Structurally-recursive binary tree checker over [lo, lo + 2^d) (pure kernel, depth ≤ 6!)
private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allPow2 f d lo && allPow2 f d (lo + 2 ^ d)

private lemma allPow2_spec (f : ℕ → Bool) :
    ∀ d lo, allPow2 f d lo = true → ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  intro d
  induction d with
  | zero =>
    intro lo h x hlo hhi
    have hx : x = lo := by omega
    subst hx; exact h
  | succ d ih =>
    intro lo h x hlo hhi
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hlt : x < lo + 2 ^ d
    · exact ih lo h.1 x hlo hlt
    · exact ih (lo + 2 ^ d) h.2 x (by omega) (by omega)

private lemma check_init_chunks {f : ℕ → Bool} {L : List ℕ} {q_next : ℕ}
    (hq : q_next ≤ 320)
    (h0 : allPow2 (fun x => !decide (x < q_next) || !f x || decide (x ∈ L)) 6 0 = true)
    (h1 : allPow2 (fun x => !decide (x < q_next) || !f x || decide (x ∈ L)) 6 64 = true)
    (h2 : allPow2 (fun x => !decide (x < q_next) || !f x || decide (x ∈ L)) 6 128 = true)
    (h3 : allPow2 (fun x => !decide (x < q_next) || !f x || decide (x ∈ L)) 6 192 = true)
    (h4 : allPow2 (fun x => !decide (x < q_next) || !f x || decide (x ∈ L)) 6 256 = true) :
    ∀ x, f x = true → x < q_next → x ∈ L := by
  intro x hfx hlt
  have htrue : (!decide (x < q_next) || !f x || decide (x ∈ L)) = true := by
    by_cases c0 : x < 64
    · exact allPow2_spec _ 6 0 h0 x (by omega) (by omega)
    · by_cases c1 : x < 128
      · exact allPow2_spec _ 6 64 h1 x (by omega) (by omega)
      · by_cases c2 : x < 192
        · exact allPow2_spec _ 6 128 h2 x (by omega) (by omega)
        · by_cases c3 : x < 256
          · exact allPow2_spec _ 6 192 h3 x (by omega) (by omega)
          · exact allPow2_spec _ 6 256 h4 x (by omega) (by omega)
  simp only [hlt, decide_true, Bool.not_true, hfx, Bool.false_or, decide_eq_true_eq] at htrue
  exact htrue

private lemma L_ge5_7_init : ∀ x, (x.Prime ∧ 5 ≤ x) → x < 29 → x ∈ L_ge5_7 := by
  have h := check_init_chunks (f := fun x => isPrimeFast x && decide (5 ≤ x))
    (L := L_ge5_7) (q_next := 29) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro x ⟨hp, h5⟩ hlt
  exact h x (by simp [prime_imp_isPrimeFast hp, h5]) hlt

private lemma L_odd_13_init : ∀ x, (x.Prime ∧ 3 ≤ x) → x < 47 → x ∈ L_odd_13 := by
  have h := check_init_chunks (f := fun x => isPrimeFast x && decide (3 ≤ x))
    (L := L_odd_13) (q_next := 47) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro x ⟨hp, h3⟩ hlt
  exact h x (by simp [prime_imp_isPrimeFast hp, h3]) hlt

private lemma L_ge5_34_init : ∀ x, (x.Prime ∧ 5 ≤ x) → x < 157 → x ∈ L_ge5_34 := by
  have h := check_init_chunks (f := fun x => isPrimeFast x && decide (5 ≤ x))
    (L := L_ge5_34) (q_next := 157) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro x ⟨hp, h5⟩ hlt
  exact h x (by simp [prime_imp_isPrimeFast hp, h5]) hlt

private lemma L_ge5_60_init : ∀ x, (x.Prime ∧ 5 ≤ x) → x < 307 → x ∈ L_ge5_60 := by
  have h := check_init_chunks (f := fun x => isPrimeFast x && decide (5 ≤ x))
    (L := L_ge5_60) (q_next := 307) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro x ⟨hp, h5⟩ hlt
  exact h x (by simp [prime_imp_isPrimeFast hp, h5]) hlt

private lemma L_2mod3_30_init : ∀ x, (x.Prime ∧ 5 ≤ x ∧ x % 3 = 2) → x < 281 → x ∈ L_2mod3_30 := by
  have h := check_init_chunks (f := fun x => isPrimeFast x && decide (5 ≤ x) && decide (x % 3 = 2))
    (L := L_2mod3_30) (q_next := 281) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro x ⟨hp, h5, hm⟩ hlt
  exact h x (by simp [prime_imp_isPrimeFast hp, h5, hm]) hlt

private lemma L_odd_60_init : ∀ x, (x.Prime ∧ 3 ≤ x) → x < 293 → x ∈ L_odd_60 := by
  have h := check_init_chunks (f := fun x => isPrimeFast x && decide (3 ≤ x))
    (L := L_odd_60) (q_next := 293) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro x ⟨hp, h3⟩ hlt
  exact h x (by simp [prime_imp_isPrimeFast hp, h3]) hlt

-- Exact primorial bounds (pure kernel norm_num)
private lemma L_ge5_7_prod_gt : 10 ^ 8 < L_ge5_7.prod * 29 := by
  norm_num [L_ge5_7]
private lemma L_odd_13_prod_gt : 10 ^ 16 < L_odd_13.prod * 47 := by
  norm_num [L_odd_13]
private lemma L_ge5_34_prod_gt : 10 ^ 60 < L_ge5_34.prod * 157 := by
  norm_num [L_ge5_34]
private lemma L_ge5_60_prod_gt : 10 ^ 120 < L_ge5_60.prod * 307 := by
  norm_num [L_ge5_60]
private lemma L_2mod3_30_prod_gt : 10 ^ 60 < L_2mod3_30.prod * 281 := by
  norm_num [L_2mod3_30]
private lemma L_odd_60_prod_gt : 10 ^ 120 < L_odd_60.prod * 293 := by
  norm_num [L_odd_60]

-- Master strict inequalities for Range 1, Range 2A, and Range 2B (pure kernel norm_num)
private lemma range1_strict_ineq :
    16 * (31 * L_ge5_7.prod) * (31 * L_odd_13.prod) * 31 <
      (2 * (31 * L_ge5_7.prod) + 30 * (L_ge5_7.map (· - 1)).prod) *
      (2 * (31 * L_odd_13.prod) + 30 * (L_odd_13.map (· - 1)).prod) * (3 * 31 - 1) := by
  norm_num [L_ge5_7, L_odd_13]

private lemma range2A_strict_ineq :
    16 * (10 ^ 8 * L_ge5_34.prod) * (10 ^ 8 * L_ge5_60.prod) * (10 ^ 8) <
      (2 * (10 ^ 8 * L_ge5_34.prod) + (10 ^ 8 - 1) * (L_ge5_34.map (· - 1)).prod) *
      (2 * (10 ^ 8 * L_ge5_60.prod) + (10 ^ 8 - 1) * (L_ge5_60.map (· - 1)).prod) * (3 * 10 ^ 8 - 1) := by
  norm_num [L_ge5_34, L_ge5_60]

private lemma range2B_strict_ineq :
    16 * (10 ^ 8 * L_2mod3_30.prod) * (10 ^ 8 * L_odd_60.prod) * (10 ^ 8) <
      (2 * (10 ^ 8 * L_2mod3_30.prod) + (10 ^ 8 - 1) * (L_2mod3_30.map (· - 1)).prod) *
      (2 * (10 ^ 8 * L_odd_60.prod) + (10 ^ 8 - 1) * (L_odd_60.map (· - 1)).prod) * (3 * 10 ^ 8 - 1) := by
  norm_num [L_2mod3_30, L_odd_60]

-- Direct elimination of p = 7 and p = 23 for ALL exponents e ≥ 1 and ALL r ≥ 3
private lemma no_r_ge_3_p_eq_23 {u₀ u₁ e : ℕ} (he : 1 ≤ e)
    (h0 : 4 * u₀ = 23 ^ (e - 1) * (3 * 23 - 1))
    (h1 : 2 * u₁ = 2 * u₀ + Nat.totient u₀)
    (h1_lt : u₁ < 23 ^ e) : False := by
  have hu0 : u₀ = 23 ^ (e - 1) * 17 := by omega
  by_cases he1 : e = 1
  · subst he1
    simp only [Nat.sub_self, pow_zero, one_mul, pow_one] at hu0 h1_lt
    rw [hu0] at h1
    have hphi17 : Nat.totient 17 = 16 := by decide
    rw [hphi17] at h1
    omega
  · have he2 : 2 ≤ e := by omega
    have hcop : Nat.Coprime (23 ^ (e - 1)) 17 := (by decide : Nat.Coprime 23 17).pow_left _
    have hphi : Nat.totient u₀ = 23 ^ (e - 2) * 22 * 16 := by
      rw [hu0, Nat.totient_mul hcop, Nat.totient_prime_pow (by decide : Nat.Prime 23) (by omega)]
      have h17 : Nat.totient 17 = 16 := by decide
      have : e - 1 - 1 = e - 2 := by omega
      rw [h17, this]
    have hp1 : 23 ^ (e - 1) = 23 ^ (e - 2) * 23 := by
      have : e - 1 = (e - 2) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    have hp2 : 23 ^ e = 23 ^ (e - 2) * 529 := by
      have : e = (e - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    rw [hphi, hu0, hp1] at h1
    have hu1_eq : u₁ = 23 ^ (e - 2) * 567 := by omega
    rw [hu1_eq, hp2] at h1_lt
    have hpos : 0 < 23 ^ (e - 2) := pow_pos (by decide) _
    nlinarith

private lemma no_r_ge_3_p_eq_7 {u₀ u₁ u₂ e : ℕ} (he : 1 ≤ e)
    (h0 : 4 * u₀ = 7 ^ (e - 1) * (3 * 7 - 1))
    (h1 : 2 * u₁ = 2 * u₀ + Nat.totient u₀)
    (h4phi1 : 4 ∣ Nat.totient u₁)
    (h2 : 2 * u₂ = 2 * u₁ + Nat.totient u₁)
    (h1_lt : u₁ < 7 ^ e)
    (h2_le : u₂ ≤ 7 ^ e) : False := by
  have hu0 : u₀ = 7 ^ (e - 1) * 5 := by omega
  by_cases he1 : e = 1
  · subst he1
    simp only [Nat.sub_self, pow_zero, one_mul, pow_one] at hu0 h1_lt
    rw [hu0] at h1
    have hphi5 : Nat.totient 5 = 4 := by decide
    rw [hphi5] at h1
    omega
  · by_cases he2 : e = 2
    · subst he2
      simp only [show 2 - 1 = 1 by decide, pow_one] at hu0
      rw [hu0] at h1
      have hphi35 : Nat.totient (7 * 5) = 24 := by decide
      rw [hphi35] at h1
      have hu1_47 : u₁ = 47 := by omega
      rw [hu1_47] at h4phi1
      have hphi47 : Nat.totient 47 = 46 := by decide
      rw [hphi47] at h4phi1
      exact absurd h4phi1 (by decide)
    · have he3 : 3 ≤ e := by omega
      have hcop5 : Nat.Coprime (7 ^ (e - 1)) 5 := (by decide : Nat.Coprime 7 5).pow_left _
      have hphi0 : Nat.totient u₀ = 7 ^ (e - 2) * 6 * 4 := by
        rw [hu0, Nat.totient_mul hcop5, Nat.totient_prime_pow (by decide : Nat.Prime 7) (by omega)]
        have h5 : Nat.totient 5 = 4 := by decide
        have : e - 1 - 1 = e - 2 := by omega
        rw [h5, this]
      have hp1 : 7 ^ (e - 1) = 7 ^ (e - 2) * 7 := by
        have : e - 1 = (e - 2) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      rw [hphi0, hu0, hp1] at h1
      have hu1_eq : u₁ = 7 ^ (e - 2) * 47 := by omega
      have hcop47 : Nat.Coprime (7 ^ (e - 2)) 47 := (by decide : Nat.Coprime 7 47).pow_left _
      have hphi1 : Nat.totient u₁ = 7 ^ (e - 3) * 6 * 46 := by
        rw [hu1_eq, Nat.totient_mul hcop47, Nat.totient_prime_pow (by decide : Nat.Prime 7) (by omega)]
        have h47 : Nat.totient 47 = 46 := by decide
        have : e - 2 - 1 = e - 3 := by omega
        rw [h47, this]
      have hp2 : 7 ^ (e - 2) = 7 ^ (e - 3) * 7 := by
        have : e - 2 = (e - 3) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      have hp3 : 7 ^ e = 7 ^ (e - 3) * 343 := by
        have : e = (e - 3) + 3 := by omega
        conv_lhs => rw [this, pow_add]; norm_num
      rw [hphi1, hu1_eq, hp2] at h2
      have hu2_eq : u₂ = 7 ^ (e - 3) * 467 := by omega
      rw [hu2_eq, hp3] at h2_le
      have hpos : 0 < 7 ^ (e - 3) := pow_pos (by decide) _
      nlinarith

-- Helper to extract u₁ = p ^ k₁ * A with A < p^2, Odd A, and (¬ 3 ∣ u₁ → ¬ 3 ∣ A)
private lemma decompose_u1 {u₀ u₁ p e : ℕ}
    (hp : p.Prime) (hmod8 : p % 8 = 7) (he : 1 ≤ e)
    (h0 : 4 * u₀ = p ^ (e - 1) * (3 * p - 1))
    (h1 : 2 * u₁ = 2 * u₀ + Nat.totient u₀)
    (hodd1 : Odd u₁) (hu1_lt : u₁ < p ^ e) :
    ∃ k₁ A, u₁ = p ^ k₁ * A ∧ 0 < A ∧ A < p ^ 2 ∧ Odd A ∧ (¬ (3 ∣ u₁) → ¬ (3 ∣ A)) := by
  have hp_ge7 : 7 ≤ p := by have := hp.two_le; omega
  by_cases he1 : e = 1
  · subst he1
    simp only [pow_one] at hu1_lt
    have hu1_pos : 0 < u₁ := by rcases hodd1 with ⟨t, rfl⟩; omega
    have hlt2 : u₁ < p ^ 2 := by nlinarith
    exact ⟨0, u₁, by simp, hu1_pos, hlt2, hodd1, id⟩
  · have he2 : 2 ≤ e := by omega
    set M := (3 * p - 1) / 4
    have hM_eq : 4 * M = 3 * p - 1 := by omega
    have hu0 : u₀ = p ^ (e - 1) * M := by
      have : 4 * u₀ = 4 * (p ^ (e - 1) * M) := by rw [h0, ← hM_eq]; ring
      omega
    have hcop_p_M : Nat.Coprime p M := by
      refine hp.coprime_iff_not_dvd.mpr fun hpM => ?_
      have h1' : p ∣ 3 * p - 1 := by rw [← hM_eq]; exact dvd_mul_of_dvd_right hpM 4
      have h2' : p ∣ 3 * p := dvd_mul_left p 3
      have h3' : p ∣ 1 := by
        have : 3 * p - 1 + 1 = 3 * p := by omega
        exact (Nat.dvd_add_right h1').mp (by rw [this]; exact h2')
      exact hp.not_dvd_one h3'
    have hphi0 : Nat.totient u₀ = p ^ (e - 2) * (p - 1) * Nat.totient M := by
      rw [hu0, Nat.totient_mul (hcop_p_M.pow_left _), Nat.totient_prime_pow hp (by omega)]
      have : e - 1 - 1 = e - 2 := by omega
      rw [this]
    have h2pm1 : 2 ∣ p - 1 := by omega
    set half := (p - 1) / 2
    have hhalf : 2 * half = p - 1 := by omega
    set A := p * M + half * Nat.totient M
    have hp_split : p ^ (e - 1) = p ^ (e - 2) * p := by
      have : e - 1 = (e - 2) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    have hu1_eq : u₁ = p ^ (e - 2) * A := by
      rw [hphi0, hu0, hp_split] at h1
      have h2A : 2 * u₁ = 2 * (p ^ (e - 2) * A) := by
        dsimp [A]
        calc 2 * u₁ = 2 * (p ^ (e - 2) * p * M) + p ^ (e - 2) * (2 * half) * Nat.totient M := by
              rw [hhalf]; exact h1
          _ = 2 * (p ^ (e - 2) * (p * M + half * Nat.totient M)) := by ring
      omega
    have hA_pos : 0 < A := by
      dsimp [A]
      have hM_pos : 0 < M := by omega
      exact Nat.add_pos_left (Nat.mul_pos hp.pos hM_pos) _
    have hpe_split : p ^ e = p ^ (e - 2) * p ^ 2 := by
      have : e = (e - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
    have hA_lt : A < p ^ 2 := by
      rw [hu1_eq, hpe_split] at hu1_lt
      exact Nat.lt_of_mul_lt_mul_left hu1_lt
    have hA_odd : Odd A := by
      have hd : A ∣ u₁ := ⟨p ^ (e - 2), by rw [hu1_eq, mul_comm]⟩
      exact Nat.odd_iff.mpr (by
        by_contra h0'
        have h2A : 2 ∣ A := by omega
        have h2u1 : 2 ∣ u₁ := dvd_trans h2A hd
        rcases hodd1 with ⟨t, ht⟩
        omega)
    have hA_not3 : ¬ (3 ∣ u₁) → ¬ (3 ∣ A) := fun hn3 h3A =>
      hn3 (dvd_trans h3A ⟨p ^ (e - 2), by rw [hu1_eq, mul_comm]⟩)
    exact ⟨e - 2, A, hu1_eq, hA_pos, hA_lt, hA_odd, hA_not3⟩

/-- **Unconditional Higher-Period Lower Bound (`r ≥ 3`, ALL exponents `e ≥ 1`):**
For EVERY eventual doubling orbit `(n, r)` with `r ≥ 3`, the universal bottleneck prime `p`
satisfies `10 ^ 60 < p` (regardless of the exponent `e ≥ 1`!), and every eventual iterate
satisfies `10 ^ 60 < g^[k] n`. -/
theorem higher_period_bottleneck_gt_ten_pow_sixty {n r : ℕ}
    (h : IsEventualDoubling n r) (hr : 3 ≤ r) :
    ∃ K p e, p.Prime ∧ p % 8 = 7 ∧ 1 ≤ e ∧ 10 ^ 60 < p ∧
      (∀ k, K ≤ k → g^[k + r] n = 2 * g^[k] n) ∧
      oddPart (g^[K + (r - 1)] n) = p ^ e ∧
      (∀ k, K ≤ k → 10 ^ 60 < g^[k] n) := by
  have ⟨he_n, hge4_n⟩ := even_and_ge_four_of_eventual_doubling h
  rcases universal_prime_power_bottleneck h with ⟨hr2, _⟩ |
      ⟨_, K, p, e, hpp, hmod8, he_pos, hK, hlast, hfirst, hnot3, hsteps, hper_all⟩
  · omega
  · -- Extract steps 0 and 1 (both < r - 1 since r ≥ 3)
    have hstep0 := hsteps 0 (by omega)
    have hstep1 := hsteps 1 (by omega)
    simp only [add_zero, zero_add] at hstep0
    set u0 := oddPart (g^[K] n)
    set u1 := oddPart (g^[K + 1] n)
    set u2 := oddPart (g^[K + 2] n)
    have hstK0 := iterate_even_ge_four hge4_n he_n K
    have hstK1 := iterate_even_ge_four hge4_n he_n (K + 1)
    have hu0_odd : Odd u0 := odd_oddPart (by omega)
    have hu1_odd : Odd u1 := odd_oddPart (by omega)
    -- Show u_i ≤ u_{r - 1} = p ^ e for all i ≤ r - 1 (and u1 < p ^ e, u2 ≤ p ^ e)
    have hmono_u : ∀ i, i ≤ r - 1 → oddPart (g^[K + i] n) ≤ p ^ e := by
      intro i hi
      -- Reverse induction on (r - 1) - i
      suffices ∀ d, d ≤ r - 1 → oddPart (g^[K + (r - 1 - d)] n) ≤ p ^ e by
        have := this (r - 1 - i) (by omega)
        have hrew : r - 1 - (r - 1 - i) = i := by omega
        rwa [hrew] at this
      intro d hd
      induction d with
      | zero =>
        simp only [Nat.sub_zero]
        exact le_of_eq hlast
      | succ d ih =>
        have hlt_step := (hsteps (r - 1 - (d + 1)) (by omega)).2.2
        have hrew : r - 1 - (d + 1) + 1 = r - 1 - d := by omega
        rw [hrew] at hlt_step
        exact le_trans (le_of_lt hlt_step) (ih (by omega))
    have hu2_le : u2 ≤ p ^ e := hmono_u 2 (by omega)
    have hu1_lt : u1 < p ^ e := lt_of_lt_of_le hstep1.2.2 hu2_le
    -- Prove 10 ^ 60 < p by contradiction!
    have hp_gt : 10 ^ 60 < p := by
      by_contra hle
      push Not at hle
      -- First rule out p < 31 (only p = 7 and p = 23 satisfy p.Prime ∧ p % 8 = 7)
      by_cases hp31 : p < 31
      · have hp_cases : p = 7 ∨ p = 23 := by
          interval_cases p <;> first | (left; rfl) | (right; rfl) | omega | (exact absurd hpp (by decide))
        rcases hp_cases with rfl | rfl
        · exact no_r_ge_3_p_eq_7 he_pos hfirst hstep0.2.1 hstep1.1 hstep1.2.1 hu1_lt hu2_le
        · exact no_r_ge_3_p_eq_23 he_pos hfirst hstep0.2.1 hu1_lt
      · push Not at hp31
        -- Decompose u0 = p^(e-1) * M and u1 = p^k1 * A
        set M := (3 * p - 1) / 4
        have hM_eq : 4 * M = 3 * p - 1 := by omega
        have hM_pos : 0 < M := by omega
        have hM_lt_p : M < p := by omega
        have hu0_fac : u0 = p ^ (e - 1) * M := by
          have : 4 * u0 = 4 * (p ^ (e - 1) * M) := by rw [hfirst, ← hM_eq]; ring
          omega
        have hM_dvd_u0 : M ∣ u0 := ⟨p ^ (e - 1), by rw [hu0_fac, mul_comm]⟩
        have hM_odd : Odd M := by
          exact Nat.odd_iff.mpr (by
            by_contra h0'
            have h2M : 2 ∣ M := by omega
            have h2u0 : 2 ∣ u0 := dvd_trans h2M hM_dvd_u0
            rcases hu0_odd with ⟨t, ht⟩; omega)
        have hM_not3 : ¬ (3 ∣ M) := fun h3M => hnot3 (dvd_trans h3M hM_dvd_u0)
        obtain ⟨k₁, A, hu1_fac, hA_pos, hA_lt_p2, hA_odd, hA_not3⟩ :=
          decompose_u1 hpp hmod8 he_pos hfirst hstep0.2.1 hu1_odd hu1_lt
        -- Split into Range 1 (31 ≤ p ≤ 10^8) and Range 2 (10^8 < p ≤ 10^60)
        by_cases hp8 : p ≤ 10 ^ 8
        · -- Range 1: 31 ≤ p ≤ 10^8
          have hM_lt : M < L_ge5_7.prod * 29 := lt_of_lt_of_le (lt_of_lt_of_le hM_lt_p hp8) (le_of_lt L_ge5_7_prod_gt)
          have hA_lt : A < L_odd_13.prod * 47 := by
            have hp2 : p ^ 2 ≤ 10 ^ 16 := by nlinarith
            exact lt_of_lt_of_le (lt_of_lt_of_le hA_lt_p2 hp2) (le_of_lt L_odd_13_prod_gt)
          have hM_P : ∀ q ∈ M.primeFactors, q.Prime ∧ 5 ≤ q :=
            fun q hq => prime_ge_five_of_odd_not_three hM_odd hM_not3 hq
          have hA_P : ∀ q ∈ A.primeFactors, q.Prime ∧ 3 ≤ q := fun q hq => by
            have hqp := (Nat.mem_primeFactors.mp hq).1
            have hqd := (Nat.mem_primeFactors.mp hq).2.1
            have hq2 : q ≠ 2 := by intro h2; subst h2; rcases hA_odd with ⟨t, ht⟩; omega
            have := hqp.two_le
            exact ⟨hqp, by omega⟩
          have hbM := primorial_totient_lower_bound (by decide) (by decide) (by decide)
            L_ge5_7_init hM_pos hM_P hM_lt
          have hbA := primorial_totient_lower_bound (by decide) (by decide) (by decide)
            L_odd_13_init hA_pos hA_P hA_lt
          have hbu0 := scale_totient_bound hpp (by decide : 1 ≤ 31) hp31 hbM (k := e - 1)
          rw [← hu0_fac] at hbu0
          have hbu1 := scale_totient_bound hpp (by decide : 1 ≤ 31) hp31 hbA (k := k₁)
          rw [← hu1_fac] at hbu1
          have hmaster := r_ge_3_two_step_master_ineq hpp he_pos hfirst hstep0.2.1 hstep1.2.1 hu2_le hbu0 hbu1
          exact contra_of_master_ineq hp31 (by decide) hmaster range1_strict_ineq
        · -- Range 2: 10^8 < p ≤ 10^60 (3-adic dichotomy on whether 3 ∣ u1!)
          push Not at hp8
          have hp8_le : 10 ^ 8 ≤ p := le_of_lt hp8
          have hA_lt_120 : A < 10 ^ 120 := by
            have hp2 : p ^ 2 ≤ (10 ^ 60) ^ 2 := Nat.pow_le_pow_left hle 2
            have h120 : (10 ^ 60 : ℕ) ^ 2 = 10 ^ 120 := by norm_num
            omega
          by_cases h3u1 : 3 ∣ u1
          · -- Case 2B: 3 ∣ u1 ⇒ EVERY prime factor of u0 (hence of M) is ≡ 2 (mod 3)!
            have hu0_2mod3 := three_dvd_next_imp_all_primes_two_mod_three hu0_odd hnot3 hstep0.2.1 h3u1
            have hM_P : ∀ q ∈ M.primeFactors, q.Prime ∧ 5 ≤ q ∧ q % 3 = 2 := fun q hq => by
              have hq_u0 : q ∈ u0.primeFactors := by
                have h1 := Nat.mem_primeFactors.mp hq
                exact Nat.mem_primeFactors.mpr ⟨h1.1, dvd_trans h1.2.1 hM_dvd_u0, by rcases hu0_odd with ⟨t, ht⟩; omega⟩
              exact hu0_2mod3 q hq_u0
            have hA_P : ∀ q ∈ A.primeFactors, q.Prime ∧ 3 ≤ q := fun q hq => by
              have hqp := (Nat.mem_primeFactors.mp hq).1
              have hqd := (Nat.mem_primeFactors.mp hq).2.1
              have hq2 : q ≠ 2 := by intro h2; subst h2; rcases hA_odd with ⟨t, ht⟩; omega
              have := hqp.two_le
              exact ⟨hqp, by omega⟩
            have hM_lt : M < L_2mod3_30.prod * 281 :=
              lt_of_lt_of_le (lt_of_lt_of_le hM_lt_p hle) (le_of_lt L_2mod3_30_prod_gt)
            have hA_lt : A < L_odd_60.prod * 293 := lt_trans hA_lt_120 L_odd_60_prod_gt
            have hbM := primorial_totient_lower_bound (by decide) (by decide) (by decide)
              L_2mod3_30_init hM_pos hM_P hM_lt
            have hbA := primorial_totient_lower_bound (by decide) (by decide) (by decide)
              L_odd_60_init hA_pos hA_P hA_lt
            have hbu0 := scale_totient_bound hpp (by norm_num : 1 ≤ 10 ^ 8) hp8_le hbM (k := e - 1)
            rw [← hu0_fac] at hbu0
            have hbu1 := scale_totient_bound hpp (by norm_num : 1 ≤ 10 ^ 8) hp8_le hbA (k := k₁)
            rw [← hu1_fac] at hbu1
            have hmaster := r_ge_3_two_step_master_ineq hpp he_pos hfirst hstep0.2.1 hstep1.2.1 hu2_le hbu0 hbu1
            exact contra_of_master_ineq hp8_le (by norm_num) hmaster range2B_strict_ineq
          · -- Case 2A: ¬ (3 ∣ u1) ⇒ BOTH M and A have all prime factors ≥ 5!
            have hM_P : ∀ q ∈ M.primeFactors, q.Prime ∧ 5 ≤ q :=
              fun q hq => prime_ge_five_of_odd_not_three hM_odd hM_not3 hq
            have hA_P : ∀ q ∈ A.primeFactors, q.Prime ∧ 5 ≤ q :=
              fun q hq => prime_ge_five_of_odd_not_three hA_odd (hA_not3 h3u1) hq
            have hM_lt : M < L_ge5_34.prod * 157 :=
              lt_of_lt_of_le (lt_of_lt_of_le hM_lt_p hle) (le_of_lt L_ge5_34_prod_gt)
            have hA_lt : A < L_ge5_60.prod * 307 := lt_trans hA_lt_120 L_ge5_60_prod_gt
            have hbM := primorial_totient_lower_bound (by decide) (by decide) (by decide)
              L_ge5_34_init hM_pos hM_P hM_lt
            have hbA := primorial_totient_lower_bound (by decide) (by decide) (by decide)
              L_ge5_60_init hA_pos hA_P hA_lt
            have hbu0 := scale_totient_bound hpp (by norm_num : 1 ≤ 10 ^ 8) hp8_le hbM (k := e - 1)
            rw [← hu0_fac] at hbu0
            have hbu1 := scale_totient_bound hpp (by norm_num : 1 ≤ 10 ^ 8) hp8_le hbA (k := k₁)
            rw [← hu1_fac] at hbu1
            have hmaster := r_ge_3_two_step_master_ineq hpp he_pos hfirst hstep0.2.1 hstep1.2.1 hu2_le hbu0 hbu1
            exact contra_of_master_ineq hp8_le (by norm_num) hmaster range2A_strict_ineq
    -- Finally deduce g^[k] n > 10 ^ 60 for all k ≥ K!
    have hgK_gt : 10 ^ 60 < g^[K] n := by
      have ha1 : 1 ≤ val2 (g^[K] n) := val2_pos_of_even (by omega) hstK0.1
      have h2a : 2 ≤ 2 ^ val2 (g^[K] n) := by
        calc 2 = 2 ^ 1 := by ring
          _ ≤ 2 ^ val2 (g^[K] n) := Nat.pow_le_pow_right (by decide) ha1
      have hdec := two_pow_val2_mul_oddPart (g^[K] n)
      have hge2u0 : 2 * u0 ≤ g^[K] n := by
        rw [← hdec]
        exact Nat.mul_le_mul_right u0 h2a
      have hpe1 : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ hpp.pos
      have h4u0_ge : 3 * p - 1 ≤ 4 * u0 := by
        rw [hfirst]
        calc 3 * p - 1 = 1 * (3 * p - 1) := (one_mul _).symm
          _ ≤ p ^ (e - 1) * (3 * p - 1) := Nat.mul_le_mul_right _ hpe1
      omega
    refine ⟨K, p, e, hpp, hmod8, he_pos, hp_gt, hK, hlast, fun k hk => ?_⟩
    have hmono := g_iterate_strictMono (by omega : 0 < n)
    by_cases hke : K = k
    · subst hke; exact hgK_gt
    · exact lt_trans hgK_gt (hmono (by omega))

/-- Clean corollary for `r ≥ 3`: every eventual iterate of any `r ≥ 3` eventual doubling orbit
strictly exceeds `10 ^ 60`. -/
theorem higher_period_eventually_gt_ten_pow_sixty {n r : ℕ}
    (h : IsEventualDoubling n r) (hr : 3 ≤ r) :
    ∀ᶠ k in atTop, 10 ^ 60 < g^[k] n := by
  obtain ⟨K, _, _, _, _, _, _, _, _, hgt⟩ := higher_period_bottleneck_gt_ten_pow_sixty h hr
  rw [Filter.eventually_atTop]
  exact ⟨K, hgt⟩

end Erdos411
