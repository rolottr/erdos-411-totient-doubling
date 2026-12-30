import Erdos411.Coverage
import Erdos411.Cutoff
import Erdos411.Seven

namespace Erdos411

open Filter Nat

namespace Search

private lemma seven_dvd {L : List ℕ} (hlen : L.length = 7) (hs : L.Pairwise (· < ·))
    (hp : ∀ q ∈ L, q.Prime ∧ 5 ≤ q)
    (he : 3 * (L.map (· - 1)).prod = 2 * L.prod + 2) : 35 ∣ L.prod := by
  cases L with
  | nil => simp at hlen
  | cons x L =>
    obtain ⟨_, hx⟩ := hp x (by simp)
    obtain ⟨hmin, hs'⟩ := List.pairwise_cons.mp hs
    by_cases h5 : x = 5
    · subst x
      by_cases h7 : 7 ∈ L
      · exact Nat.mul_dvd_mul (dvd_refl 5) (List.dvd_prod h7)
      have hp' : ∀ q ∈ L, q.Prime ∧ 5 ≤ q ∧ 8 ≤ q := by
        intro q hq
        have hprime := (hp q (by simp [hq])).1
        have h6 : q ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hprime)
        have hne : q ≠ 7 := fun h => h7 (h ▸ hq)
        have := hmin q hq
        exact ⟨hprime, by omega, by omega⟩
      have he' : 12 * (L.map (· - 1)).prod = 10 * L.prod + 2 := by
        simp only [List.map_cons, List.prod_cons] at he
        norm_num at he
        linarith
      obtain ⟨t, ht⟩ := coverage (n := 4) (by simp at hlen; omega) hs' hp' he'
      exact (ht 0 0 (Nat.zero_le _) (Or.inr rfl) seven_five_without_seven).elim
    · have hp' : ∀ q ∈ x::L, q.Prime ∧ 5 ≤ q ∧ 6 ≤ q := by
        intro q hq
        refine ⟨(hp q hq).1, (hp q hq).2, ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · omega
        have := hmin q hq
        omega
      obtain ⟨t, ht⟩ := coverage (n := 5) hlen hs hp' he
      exact (ht 0 0 (Nat.zero_le _) (Or.inr rfl) seven_without_five).elim

lemma list_gap {L : List ℕ} (hs : L.Pairwise (· < ·))
    (hp : ∀ q ∈ L, q.Prime ∧ 5 ≤ q)
    (he : 3 * (L.map (· - 1)).prod = 2 * L.prod + 2) :
    L.length ≤ 4 ∨ (7 ≤ L.length ∧ (L.length = 7 → 35 ∣ L.prod)) := by
  have hp' : ∀ q ∈ L, q.Prime ∧ 5 ≤ q ∧ 5 ≤ q := fun q hq =>
    ⟨(hp q hq).1, (hp q hq).2, (hp q hq).2⟩
  by_cases h : L.length = 5
  · obtain ⟨t, ht⟩ := coverage (n := 3) h hs hp' he
    exact (ht 0 0 (Nat.zero_le _) (Or.inr rfl) five).elim
  by_cases h' : L.length = 6
  · obtain ⟨t, ht⟩ := coverage (n := 4) h' hs hp' he
    obtain ⟨lo, hi, hlo, hhi, hc⟩ := six t
    exact (ht lo hi hlo hhi hc).elim
  exact or_iff_not_imp_left.mpr fun _ => ⟨by omega, fun h7 => seven_dvd h7 hs hp he⟩

end Search

/-- No ceiling on M. The seven-factor case must contain both 5 and 7. -/
theorem period_two_gap {M : ℕ} (hodd : Odd M) (heq : 3 * φ M = 2 * (M+1)) :
    M.primeFactors.card ≤ 4 ∨
    (7 ≤ M.primeFactors.card ∧ (M.primeFactors.card = 7 → 35 ∣ M)) := by
  have hs := coprime_totient_imp_squarefree hodd.pos (odd_r2_eq_coprime_totient hodd heq)
  let L := M.primeFactors.sort (· ≤ ·)
  have hL : L.Pairwise (· < ·) := by
    have hnd := M.primeFactors.sort_nodup (· ≤ ·)
    have hle := M.primeFactors.pairwise_sort (· ≤ ·)
    exact (List.pairwise_and_iff.mpr ⟨hle, hnd⟩).imp fun h => lt_of_le_of_ne h.1 h.2
  have hp : ∀ q ∈ L, q.Prime ∧ 5 ≤ q := fun q hq =>
    prime_ge_five_of_odd_not_three hodd (by omega) ((Finset.mem_sort (· ≤ ·)).mp hq)
  have hprod : L.prod = M := (list_prod_sort_eq _).trans (squarefree_prod_primeFactors hodd.pos hs)
  have hphi : (L.map (· - 1)).prod = φ M :=
    (list_map_prod_sort_eq _ _).trans (squarefree_totient_eq_prod hodd.pos hs).symm
  have hg := Search.list_gap hL hp (by rw [hprod, hphi]; omega)
  rwa [show L.length = M.primeFactors.card from Finset.length_sort _, hprod] at hg

theorem odd_r2_eq_card_le_six {M : ℕ} (hodd : Odd M) (heq : 3 * φ M = 2 * (M+1))
    (hcard : M.primeFactors.card ≤ 6) : M ∈ ({5, 35, 1295, 1679615} : Finset ℕ) := by
  have := period_two_gap hodd heq
  exact odd_r2_eq_card_le_four hodd heq (by omega)

def Enters (n : ℕ) : Prop :=
  ∃ j l, 1 ≤ l ∧ ∃ q ∈ ({2,3,5,7,35,47} : Finset ℕ), g^[j] n = 2 ^ l * q

def Obstruction (m p : ℕ) : Prop :=
  Odd m ∧ 3 * φ m = 2 * (m + 1) ∧ 4*m + 1 = 3*p ∧ p.Prime ∧
  7 ≤ m.primeFactors.card ∧ (m.primeFactors.card = 7 → 35 ∣ m)

theorem period_two_alternative {n : ℕ} (h : IsEventualDoubling n 2) :
    Enters n ∨ ∃ m p, Obstruction m p ∧ ∀ N, ∃ k ≥ N, oddPart (g^[k] n) = m := by
  rcases r2_prime_and_cyclic_structure h with ⟨j,l,hl,h2 | h3⟩ |
    ⟨K,l,p,m,hl,hp,_,hm,_,hK,hg,_,h4,hphi,_⟩
  · exact Or.inl ⟨j,l,hl,2,by simp,h2⟩
  · exact Or.inl ⟨j,l,hl,3,by simp,h3⟩
  rcases period_two_gap hm hphi with hsmall | ⟨h7,h35⟩
  · left
    have hs := odd_r2_eq_card_le_four hm hphi hsmall
    fin_cases hs
    · exact ⟨K,l,hl,5,by simp,hg⟩
    · exact ⟨K,l,hl,35,by simp,hg⟩
    · rw [show p = 11 * 157 by omega] at hp
      exact (Nat.not_prime_mul (by decide : 11 ≠ 1) (by decide : 157 ≠ 1) hp).elim
    · rw [show p = 23 * 97369 by omega] at hp
      exact (Nat.not_prime_mul (by decide : 23 ≠ 1) (by decide : 97369 ≠ 1) hp).elim
  right
  refine ⟨m,p,⟨hm,hphi,h4,hp,h7,h35⟩,fun N => ⟨K+2*N,by omega,?_⟩⟩
  have hit : g^[K+2*N] n = 2^N * g^[K] n := by
    induction N with
    | zero => simp
    | succ i ih =>
      rw [show K+2*(i+1) = K+2*i+2 by omega, hK _ (by omega), ih, pow_succ']
      ring
  rw [hit, hg, ← mul_assoc, ← pow_add, oddPart_two_pow_mul hm]

theorem erdos_411_r2_iff_cambie_of_card_le_six {n : ℕ}
    (hcard : ∀ᶠ k in atTop, (oddPart (g^[k] n)).primeFactors.card ≤ 6) :
    IsEventualDoubling n 2 ↔ Enters n := by
  refine ⟨fun h => ?_, cambie_family_is_solution⟩
  rcases period_two_alternative h with he | ⟨m,p,⟨_,_,_,_,h7,_⟩,ht⟩
  · exact he
  obtain ⟨N,hN⟩ := eventually_atTop.mp hcard
  obtain ⟨k,hk,hkm⟩ := ht N
  have := hN k hk
  rw [hkm] at this
  omega

end Erdos411
