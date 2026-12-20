import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

namespace Erdos411

open Filter Nat

/-- The Erdős–Graham iterated totient map $g(n) = n + \varphi(n)$, matching `upstream_411.lean`. -/
def g (n : ℕ) : ℕ := n + Nat.totient n

/-- Eventual doubling at period `r`: $n > 0$, $r > 0$, and $g_{k+r}(n) = 2 g_k(n)$ for all large $k$. -/
def IsEventualDoubling (n r : ℕ) : Prop :=
  0 < n ∧ 0 < r ∧ ∀ᶠ k in atTop, g^[k + r] n = 2 * g^[k] n

theorem g_zero : g 0 = 0 := by
  simp [g]

theorem g_iterate_zero (k : ℕ) : g^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, g_zero]

theorem g_pos {n : ℕ} (hn : 0 < n) : 0 < g n := by
  unfold g
  exact Nat.add_pos_left hn _

theorem lt_g {n : ℕ} (hn : 0 < n) : n < g n := by
  unfold g
  exact Nat.lt_add_of_pos_right (Nat.totient_pos.mpr hn)

theorem g_iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < g^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact g_pos ih

theorem g_iterate_strictMono {n : ℕ} (hn : 0 < n) : StrictMono (fun k => g^[k] n) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [Function.iterate_succ_apply']
  exact lt_g (g_iterate_pos hn k)

theorem g_lt_two_mul {m : ℕ} (hm : 2 ≤ m) : g m < 2 * m := by
  unfold g
  have hlt : Nat.totient m < m := Nat.totient_lt m (by omega)
  omega

theorem g_two_mul {a : ℕ} (ha : 2 ∣ a) : g (2 * a) = 2 * g a := by
  unfold g
  rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two ha]
  ring

theorem g_two_pow_mul {a : ℕ} (ha : 2 ∣ a) (k : ℕ) : g (2 ^ k * a) = 2 ^ k * g a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd : 2 ∣ 2 ^ k * a := dvd_mul_of_dvd_right ha _
    rw [pow_succ', mul_assoc, g_two_mul hd, ih]
    ring

theorem two_dvd_g {m : ℕ} (hm : 2 < m) (h : 2 ∣ m) : 2 ∣ g m := by
  unfold g
  exact Nat.dvd_add h (Nat.totient_even hm).two_dvd

theorem odd_g_of_odd_ge_three {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) : Odd (g m) ∧ 3 ≤ g m := by
  unfold g
  have hev : Even (Nat.totient m) := Nat.totient_even (by omega)
  exact ⟨hodd.add_even hev, by omega⟩

theorem iterate_odd_of_odd_ge_three {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k : ℕ) :
    Odd (g^[k] n) ∧ 3 ≤ g^[k] n := by
  induction k with
  | zero => exact ⟨hodd, hn⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact odd_g_of_odd_ge_three ih.2 ih.1

theorem g_one : g 1 = 2 := by decide
theorem g_two : g 2 = 3 := by decide
theorem g_three : g 3 = 5 := by decide

theorem iterate_two_odd {k : ℕ} (hk : 1 ≤ k) : Odd (g^[k] 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_add_apply, Function.iterate_one, g_two]
  exact (iterate_odd_of_odd_ge_three (by decide) (by decide) m).1

theorem iterate_one_odd {k : ℕ} (hk : 2 ≤ k) : Odd (g^[k] 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_add_apply]
  have h2 : g^[2] 1 = 3 := by decide
  rw [h2]
  exact (iterate_odd_of_odd_ge_three (by decide) (by decide) m).1

theorem iterate_even_ge_four {n : ℕ} (hn : 4 ≤ n) (heven : Even n) (k : ℕ) :
    Even (g^[k] n) ∧ 4 ≤ g^[k] n := by
  induction k with
  | zero => exact ⟨heven, hn⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hd : 2 ∣ g^[k] n := ih.1.two_dvd
    have hdg : 2 ∣ g (g^[k] n) := two_dvd_g (by omega) hd
    have hge : 4 ≤ g (g^[k] n) := le_trans ih.2 (Nat.le_add_right _ _)
    exact ⟨even_iff_two_dvd.mpr hdg, hge⟩

/-- Global parity & small-seed impossibility: no odd `n` and no `n ≤ 2` can ever satisfy
eventual doubling for any `r > 0`. -/
theorem no_solution_of_odd_or_le_two (n r : ℕ) (hn : 0 < n) (hr : 0 < r)
    (hbad : Odd n ∨ n ≤ 2) :
    ¬ ∀ᶠ k in atTop, g^[k + r] n = 2 * g^[k] n := by
  intro h
  rw [Filter.eventually_atTop] at h
  obtain ⟨K, hK⟩ := h
  let k := max K 2
  have hkK : K ≤ k := le_max_left _ _
  have hkeq : g^[k + r] n = 2 * g^[k] n := hK k hkK
  have hev : Even (g^[k + r] n) := ⟨g^[k] n, by omega⟩
  have hodd : Odd (g^[k + r] n) := by
    rcases hbad with hoddn | hle2
    · by_cases h1 : n = 1
      · subst h1
        exact iterate_one_odd (by omega)
      · have hge3 : 3 ≤ n := by
          rcases hoddn with ⟨t, ht⟩
          omega
        exact (iterate_odd_of_odd_ge_three hge3 hoddn (k + r)).1
    · have hcases : n = 1 ∨ n = 2 := by omega
      rcases hcases with rfl | rfl
      · exact iterate_one_odd (by omega)
      · exact iterate_two_odd (by omega)
  exact (Nat.not_even_iff_odd.mpr hodd) hev

/-- Every eventual doubling solution `(n, r)` must start at an even `n ≥ 4`. -/
theorem even_and_ge_four_of_eventual_doubling {n r : ℕ} (h : IsEventualDoubling n r) :
    Even n ∧ 4 ≤ n := by
  obtain ⟨hn, hr, hev⟩ := h
  have hnotbad : ¬ (Odd n ∨ n ≤ 2) := fun hb => no_solution_of_odd_or_le_two n r hn hr hb hev
  push Not at hnotbad
  have heven : Even n := Nat.not_odd_iff_even.mp hnotbad.1
  rcases heven with ⟨t, ht⟩
  exact ⟨⟨t, ht⟩, by omega⟩

/-- Global `r = 1` impossibility: for all `n > 0`, `g^[k + 1] n = 2 * g^[k] n` never holds
eventually. -/
theorem no_solution_r_eq_one (n : ℕ) (hn : 0 < n) :
    ¬ ∀ᶠ k in atTop, g^[k + 1] n = 2 * g^[k] n := by
  intro h
  rw [Filter.eventually_atTop] at h
  obtain ⟨K, hK⟩ := h
  let k := max K 1
  have hkeq : g^[k + 1] n = 2 * g^[k] n := hK k (le_max_left _ _)
  have hk1 : 1 ≤ k := le_max_right _ _
  have hge2 : 2 ≤ g^[k] n := by
    have hmono := g_iterate_strictMono hn
    have hlt : g^[0] n < g^[k] n := hmono (by omega)
    simp only [Function.iterate_zero, id_eq] at hlt
    omega
  have hlt : g^[k + 1] n < 2 * g^[k] n := by
    rw [Function.iterate_succ_apply']
    exact g_lt_two_mul hge2
  omega

/-- If `a > 2` is even and `g (g a) = 2 * a`, then `g^[k + 2] a = 2 * g^[k] a` for all `k`. -/
theorem iterate_add_two_eq {a : ℕ} (ha : 2 < a) (ha2 : 2 ∣ a) (h2 : g (g a) = 2 * a) (k : ℕ) :
    g^[k + 2] a = 2 * g^[k] a ∧ 2 < g^[k] a ∧ 2 ∣ g^[k] a := by
  induction k with
  | zero => exact ⟨by simp [Function.iterate_succ_apply', h2], ha, ha2⟩
  | succ k ih =>
    obtain ⟨hk, hlt, hdvd⟩ := ih
    have hlt' : 2 < g^[k + 1] a := by
      rw [Function.iterate_succ_apply']
      exact lt_of_lt_of_le hlt (Nat.le_add_right _ _)
    refine ⟨?_, hlt', ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (n := k), hk, g_two_mul hdvd]
    · rw [Function.iterate_succ_apply']
      exact two_dvd_g hlt hdvd

/-- Sufficiency direction of Cambie's conjecture: every `n` whose orbit reaches `2^l * q`
with `l ≥ 1` and `q ∈ {2, 3, 5, 7, 35, 47}` is a solution with `r = 2`. -/
theorem cambie_family_is_solution {n : ℕ}
    (h : ∃ j l, 1 ≤ l ∧ ∃ q ∈ ({2, 3, 5, 7, 35, 47} : Finset ℕ), g^[j] n = 2 ^ l * q) :
    IsEventualDoubling n 2 := by
  obtain ⟨j, l, hl, q, hq, hgj⟩ := h
  have hqpos : 0 < q := by
    fin_cases hq <;> decide
  have hnpos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    rw [g_iterate_zero] at hgj
    have hpos : 0 < 2 ^ l * q := Nat.mul_pos (pow_pos (by decide) l) hqpos
    omega
  refine ⟨hnpos, by decide, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨j, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have ha_eq : g^[m + j] n = g^[m] (2 ^ l * q) := by
    rw [Function.iterate_add_apply, hgj]
  have ha_eq2 : g^[m + j + 2] n = g^[m + 2] (2 ^ l * q) := by
    have : m + j + 2 = (m + 2) + j := by omega
    rw [this, Function.iterate_add_apply, hgj]
  rw [ha_eq, ha_eq2]
  have h2q_base : g (g (2 * q)) = 2 * (2 * q) := by
    fin_cases hq <;> decide
  have hbase_ge : 2 < 2 ^ l * q := by
    have h2l : 2 ≤ 2 ^ l := by
      calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl
    have hq2 : 2 ≤ q := by fin_cases hq <;> decide
    nlinarith
  have hdvd : 2 ∣ 2 ^ l * q := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) q
  have hgg : g (g (2 ^ l * q)) = 2 * (2 ^ l * q) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hl
    have hrew : 2 ^ (t + 1) * q = 2 ^ t * (2 * q) := by ring
    rw [hrew]
    have hd2q : 2 ∣ 2 * q := dvd_mul_right 2 q
    have hdg2q : 2 ∣ g (2 * q) := two_dvd_g (by
      have hq2 : 2 ≤ q := by fin_cases hq <;> decide
      omega) hd2q
    rw [g_two_pow_mul hd2q t, g_two_pow_mul hdg2q t, h2q_base]
    ring
  exact (iterate_add_two_eq hbase_ge hdvd hgg m).1

/-- Explicit transient family: `g (2 ^ a * 3 ^ (b + 1)) = 2 ^ (a + 2) * 3 ^ b` for `a ≥ 1`. -/
theorem g_two_pow_three_pow {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    g (2 ^ a * 3 ^ (b + 1)) = 2 ^ (a + 2) * 3 ^ b := by
  unfold g
  have hcop : Nat.Coprime (2 ^ a) (3 ^ (b + 1)) :=
    Nat.Coprime.pow a (b + 1) (by decide)
  rw [Nat.totient_mul hcop,
    Nat.totient_prime_pow Nat.prime_two (by omega),
    Nat.totient_prime_pow_succ Nat.prime_three]
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  simp only [Nat.add_sub_cancel]
  ring

/-- Iterating `b` times sends `2 ^ a * 3 ^ b` to `2 ^ (a + 2 * b)`. -/
theorem iterate_two_pow_three_pow {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    g^[b] (2 ^ a * 3 ^ b) = 2 ^ (a + 2 * b) := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply, g_two_pow_three_pow ha b]
    have := ih (a := a + 2) (by omega)
    convert this using 2
    ring

/-- Every `2 ^ a * 3 ^ b` with `a ≥ 1` and `(a ≥ 2 ∨ b ≥ 1)` is an `r = 2` eventual doubling solution. -/
theorem transient_two_pow_three_pow_solution {a b : ℕ} (ha : 1 ≤ a) (hge : 2 ≤ a ∨ 1 ≤ b) :
    IsEventualDoubling (2 ^ a * 3 ^ b) 2 := by
  apply cambie_family_is_solution
  refine ⟨b, a + 2 * b - 1, by omega, 2, by simp, ?_⟩
  rw [iterate_two_pow_three_pow ha b]
  have h1 : a + 2 * b = (a + 2 * b - 1) + 1 := by omega
  conv_lhs => rw [h1, pow_succ]

end Erdos411
