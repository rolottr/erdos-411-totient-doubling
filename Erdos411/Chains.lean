import Erdos411.Drift

namespace Erdos411

open Nat

/-- A chain starts at q. Each link goes from a prime to a prime one modulo it.
The weight is the sum of the positive exponents witnessed at the primes. -/
inductive PrimeChain (u : ℕ) : ℕ → ℕ → Prop
  | single {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) (hd : q ^ a ∣ u) : PrimeChain u q a
  | link {q a t b : ℕ} (hq : q.Prime) (ha : 1 ≤ a) (hd : q ^ a ∣ u)
      (ht : q ∣ t-1) (tail : PrimeChain u t b) : PrimeChain u q (a+b)

namespace PrimeChain

lemma head {u q a : ℕ} (h : PrimeChain u q a) : q.Prime ∧ q ∣ u ∧ 1 ≤ a := by
  cases h with
  | single hq ha hd => exact ⟨hq, (dvd_pow_self _ (by omega)).trans hd, ha⟩
  | link hq ha hd _ _ => exact ⟨hq, (dvd_pow_self _ (by omega)).trans hd, by omega⟩

private lemma carry {u v d : ℕ} (hu : Odd u) (h : 2*v = 2*u + φ u)
    (hd : d ∣ u) (hf : d ∣ φ u) : d ∣ v := by
  have hc : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h2 => hu.not_two_dvd_nat (h2.trans hd))).symm
  apply hc.dvd_of_dvd_mul_left
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_right hd _) hf

private lemma retain {u v q t a : ℕ} (hu : Odd u) (h : 2*v = 2*u + φ u)
    (hq : q.Prime) (ha : 1 ≤ a) (hd : q ^ a ∣ u)
    (ht : t.Prime) (htd : t ∣ u) (hqt : q ∣ t-1) : q ^ a ∣ v := by
  have hlt : q < t := by
    have ht2 := ht.two_le
    have hle : q ≤ t-1 := Nat.le_of_dvd (by omega) hqt
    omega
  have hc := ((Nat.coprime_primes hq ht).mpr hlt.ne).pow_left a
  have hf := Nat.totient_dvd_of_dvd (hc.mul_dvd_of_dvd_of_dvd hd htd)
  rw [Nat.totient_mul hc, Nat.totient_prime_pow hq (by omega), Nat.totient_prime ht] at hf
  apply carry hu h hd
  refine dvd_trans ?_ hf
  conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ]
  exact Nat.mul_dvd_mul (dvd_mul_right _ _) hqt

/-- One step can remove at most one unit from the end of the chain. -/
theorem step {u v q a : ℕ} (chain : PrimeChain u q a)
    (hu : Odd u) (h : 2*v = 2*u + φ u) : a = 1 ∨ PrimeChain v q (a-1) := by
  induction chain with
  | @single q a hq ha hd =>
    by_cases h1 : a = 1
    · exact Or.inl h1
    have hf := Nat.totient_dvd_of_dvd hd
    rw [Nat.totient_prime_pow hq (by omega)] at hf
    exact Or.inr (.single hq (by omega) (carry hu h
      ((Nat.pow_dvd_pow q (Nat.sub_le a 1)).trans hd) ((dvd_mul_right _ _).trans hf)))
  | @link q a t b hq ha hd hqt tail ih =>
    obtain ⟨ht,htd,hb⟩ := tail.head
    have hv := retain hu h hq ha hd ht htd hqt
    right
    rcases ih with rfl | ih
    · simpa using (PrimeChain.single hq ha hv)
    · rw [show a+b-1 = a+(b-1) by omega]
      exact .link hq ha hv hqt ih

end PrimeChain

namespace RisingArc

variable {u : ℕ → ℕ} {s p e : ℕ} (h : RisingArc u s p e)
include h

/-- Only the head must differ from the bottleneck prime. The tail may contain p. -/
theorem chain_bound {i q w : ℕ} (hi : i ≤ s) (hne : q ≠ p)
    (hc : PrimeChain (u i) q w) : i + w ≤ s := by
  suffices aux : ∀ j i w, i+j = s → PrimeChain (u i) q w → w ≤ j by
    have := aux (s-i) i w (by omega) hc
    omega
  intro j
  induction j with
  | zero =>
    intro i w hij hh
    obtain ⟨hq, hd, _⟩ := hh.head
    rw [show i = s by omega, h.last] at hd
    exact (hne ((Nat.prime_dvd_prime_iff_eq hq h.prime).mp (hq.dvd_of_dvd_pow hd))).elim
  | succ j ih =>
    intro i w hij hh
    rcases hh.step (h.odd i) (h.step i (by omega)) with h1 | hnext
    · omega
    have := ih (i+1) (w-1) (by omega) hnext
    omega

/-- A prime entering or leaving the support excludes its square and all
prime factors congruent to one modulo that prime at the departure state. -/
theorem switch {i q : ℕ} (hi : i < s) (hq : q.Prime) (hodd : q ≠ 2)
    (change : ¬ (q ∣ u i ↔ q ∣ u (i+1))) :
    ¬ q ∣ φ (u i) ∧ ¬ q^2 ∣ u i ∧
    ∀ t : ℕ, t.Prime → t ∣ u i → ¬ q ∣ t-1 := by
  have hn : ¬ q ∣ φ (u i) := by
    intro hd
    have hc := (Nat.coprime_primes hq Nat.prime_two).mpr hodd
    apply change
    constructor
    · intro hd0
      apply hc.dvd_of_dvd_mul_left
      rw [h.step i hi]
      exact dvd_add (dvd_mul_of_dvd_right hd0 _) hd
    · intro hd1
      have hh := dvd_mul_of_dvd_right hd1 2
      rw [h.step i hi] at hh
      exact hc.dvd_of_dvd_mul_left ((Nat.dvd_add_left hd).mp hh)
  refine ⟨hn, fun hd => hn (prime_sq_dvd_imp_dvd_totient hq (by simpa [sq] using hd)),
    fun t ht htd hqt => hn (hqt.trans (prime_dvd_imp_pred_dvd_totient ht htd))⟩

end RisingArc

theorem chain_witness : PrimeChain (3^2 * 7 * 43) 3 4 :=
  .link (a := 2) (t := 7) (b := 2) (by decide) (by decide) (by decide) (by decide)
    (.link (a := 1) (t := 43) (b := 1) (by decide) (by decide) (by decide) (by decide)
      (.single (by decide) (by decide) (by decide)))

end Erdos411
