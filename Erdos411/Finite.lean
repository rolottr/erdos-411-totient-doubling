import Erdos411.Coverage

namespace Erdos411

open Nat

/-- Prefix D starts at 1. Each extension by x takes (3k+2)D to at most its square. -/
private lemma prefix_bound {k D a : ℕ} {L : List ℕ}
    (hD : 1 ≤ D) (ha : a ≤ 3*D) (hlen : L.length ≤ k)
    (hs : L.Pairwise (· < ·)) (hp : ∀ q ∈ L, 5 ≤ q)
    (he : a * (L.map (· - 1)).prod = 2*D * L.prod + 2) :
    (3*k+2)*D*L.prod ≤ ((3*k+2)*D)^(2^L.length) := by
  induction L generalizing D a with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hlt, hs'⟩ := List.pairwise_cons.mp hs
    have hx := hp x (by simp)
    have hupper := (Search.bounds hx hlt he).2
    have hd := Search.strict he
    have hk : L.length+1 ≤ k := hlen
    have h1 := (Nat.le_div_iff_mul_le (by omega : 0 < a-2*D)).mp hupper
    have h2 := Nat.le_mul_of_pos_right x (by omega : 0 < a-2*D)
    have hx' : x ≤ (3*k+2)*D := by
      linarith [Nat.mul_le_mul hk ha]
    have ha' : a*(x-1) ≤ 3*(D*x) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul ha (Nat.sub_le _ _)
    have he' : a*(x-1)*(L.map (· - 1)).prod = 2*(D*x)*L.prod+2 := by
      simpa only [List.map_cons, List.prod_cons, mul_assoc] using he
    have step := ih (Nat.mul_pos hD (by omega : 0 < x)) ha' (by omega) hs'
      (fun q hq => hp q (by simp [hq])) he'
    rw [List.prod_cons, List.length_cons, pow_succ', pow_mul]
    calc
      _ = (3*k+2)*(D*x)*L.prod := by ring
      _ ≤ ((3*k+2)*(D*x))^(2^L.length) := step
      _ ≤ _ := Nat.pow_le_pow_left (by rw [sq, ← mul_assoc]; exact Nat.mul_le_mul_left _ hx') _

/-- Every length is effectively finite, independent of any primality condition on the partner. -/
theorem effective_size {m : ℕ} (hm : Odd m) (he : 3 * φ m = 2 * (m + 1))
    {k : ℕ} (hk : m.primeFactors.card ≤ k) :
    (3*k+2) * m ≤ (3*k+2)^(2^k) := by
  have hs := coprime_totient_imp_squarefree hm.pos (odd_r2_eq_coprime_totient hm he)
  let L := m.primeFactors.sort (· ≤ ·)
  have hL : L.Pairwise (· < ·) := by
    have hnd := m.primeFactors.sort_nodup (· ≤ ·)
    have hle := m.primeFactors.pairwise_sort (· ≤ ·)
    exact (List.pairwise_and_iff.mpr ⟨hle, hnd⟩).imp fun h => lt_of_le_of_ne h.1 h.2
  have hp : ∀ q ∈ L, 5 ≤ q := fun q hq =>
    (prime_ge_five_of_odd_not_three hm (by omega) ((Finset.mem_sort (· ≤ ·)).mp hq)).2
  have hprod : L.prod = m := (list_prod_sort_eq _).trans (squarefree_prod_primeFactors hm.pos hs)
  have hphi : (L.map (· - 1)).prod = φ m :=
    (list_map_prod_sort_eq _ _).trans (squarefree_totient_eq_prod hm.pos hs).symm
  have hlen : L.length ≤ k := (Finset.length_sort _).le.trans hk
  have ht := prefix_bound (D := 1) (a := 3) le_rfl le_rfl hlen hL hp
    (by rw [hprod, hphi]; omega)
  rw [hprod, mul_one] at ht
  exact ht.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hlen))

end Erdos411
