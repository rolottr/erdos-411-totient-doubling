import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Erdos411.Main

namespace Erdos411.Mean

open Finset Real

noncomputable section

def mass (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 + (p : ℝ)⁻¹)

def cost (S : Finset ℕ) : ℝ := ∑ p ∈ S, log (p : ℝ) / (p+1)

def num (T : Finset ℕ) : ℕ := ∏ p ∈ T, p

lemma num_pos {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hT : T ∈ S.powerset) :
    0 < num T := prod_pos fun p hp => (hS p (mem_powerset.mp hT hp)).pos

lemma mass_pos (S : Finset ℕ) : 0 < mass S := by
  apply prod_pos
  intros
  positivity

lemma mass_identity (S : Finset ℕ) :
    ∑ T ∈ S.powerset, (num T : ℝ)⁻¹ = mass S := by
  simp only [mass, prod_one_add, num, Nat.cast_prod, prod_inv_distrib]

lemma cost_bound {n Y : ℕ} (hn : 0 < n) (hY : 0 < Y) :
    cost n.primeFactors ≤ log Y + log n / Y := by
  have yp : 0 < (Y : ℝ) := by exact_mod_cast hY
  have hfac : ∑ p ∈ n.primeFactors, ((Y / p : ℕ) : ℝ) * log p ≤ (Y : ℝ) * log Y := by
    let B := n.primeFactors.filter (fun p => p ≤ Y)
    have hsub : B ⊆ Y.factorial.primeFactors := by
      intro p hp
      have ⟨hpn,hpy⟩ := mem_filter.mp hp
      have hp' := (Nat.mem_primeFactors.mp hpn).1
      exact hp'.mem_primeFactors (Nat.dvd_factorial hp'.pos hpy) Y.factorial_ne_zero
    have le : ∏ p ∈ n.primeFactors, p ^ (Y / p) ≤ Y.factorial := by
      calc
        _ = ∏ p ∈ B, p ^ (Y / p) := by
          symm
          apply prod_subset (filter_subset _ _)
          intro p hp hnot
          have hgt : Y < p := lt_of_not_ge (fun h => hnot (mem_filter.mpr ⟨hp,h⟩))
          rw [Nat.div_eq_of_lt hgt, pow_zero]
        _ ≤ ∏ p ∈ Y.factorial.primeFactors, p ^ (Y / p) := by
          apply Nat.le_of_dvd _ (prod_dvd_prod_of_subset _ _ _ hsub)
          exact prod_pos fun p hp => pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
        _ ≤ ∏ p ∈ Y.factorial.primeFactors, p ^ (Y.factorial.factorization p) := by
          apply prod_le_prod
          intro p hp
          have hpr := (Nat.mem_primeFactors.mp hp).1
          apply Nat.pow_le_pow_right hpr.pos
          rw [Nat.factorization_factorial hpr (show Nat.log p Y < Nat.log p Y + 2 by omega)]
          simpa using single_le_sum (f := fun i => Y / p^i) (fun i _ => Nat.zero_le _)
            (show 1 ∈ Ico 1 (Nat.log p Y + 2) by simp)
        _ = _ := by
          simpa only [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self Y.factorial_ne_zero
    have hpos : 0 < ∏ p ∈ n.primeFactors, p ^ (Y/p) :=
      prod_pos fun p hp => pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
    have ht := log_le_log (by exact_mod_cast hpos : (0:ℝ) < ↑(∏ p ∈ n.primeFactors, p ^ (Y/p)))
      (by exact_mod_cast le.trans (Nat.factorial_le_pow Y) :
        (↑(∏ p ∈ n.primeFactors, p ^ (Y/p)) : ℝ) ≤ ↑(Y^Y))
    push_cast at ht
    rw [Real.log_prod (fun p hp => pow_ne_zero _
      (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)), log_pow] at ht
    simpa only [log_pow] using ht
  have hrad : ∑ p ∈ n.primeFactors, log (p : ℝ) ≤ log n := by
    have hp : 0 < ∏ p ∈ n.primeFactors, p :=
      prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
    have ht := log_le_log (by exact_mod_cast hp : (0:ℝ) < ↑(∏ p ∈ n.primeFactors, p))
      (by exact_mod_cast prod_primeFactors_le_self hn :
        (↑(∏ p ∈ n.primeFactors, p) : ℝ) ≤ n)
    push_cast at ht
    rw [Real.log_prod (fun p h => by exact_mod_cast (Nat.mem_primeFactors.mp h).1.ne_zero)] at ht
    exact ht
  apply le_of_mul_le_mul_left _ yp
  unfold cost
  rw [mul_sum, mul_add, mul_div_cancel₀ _ yp.ne']
  refine le_trans ?_ (add_le_add hfac hrad)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hpr := (Nat.mem_primeFactors.mp hp).1
  have hnlog : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hpr.one_le)
  have hy : (Y : ℝ) ≤ ((Y/p : ℕ) + 1 : ℝ) * (p+1) := by
    have hlt : Y < (Y/p+1)*p := (Nat.div_lt_iff_lt_mul hpr.pos).mp (Nat.lt_succ_self _)
    exact le_trans (by exact_mod_cast hlt.le : (Y : ℝ) ≤ ((Y/p : ℕ) + 1 : ℝ) * p)
      (by gcongr; linarith)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (p:ℝ)+1)]
  nlinarith [mul_le_mul_of_nonneg_right hy hnlog]

lemma ratio_factor {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {b : ℕ} (hb : 2 ≤ b)
    (hl : ∀ p ∈ S, b ≤ p) :
    (b:ℝ) - 1 ≤ b * ∏ p ∈ S, ((1 + (p:ℝ)⁻¹) * ((p-1 : ℕ) / (p:ℝ))) := by
  induction S using Finset.induction_on_min generalizing b with
  | empty => simp
  | @insert p S hs ih =>
    have hp := hS p (mem_insert_self _ _)
    have hbp := hl p (mem_insert_self _ _)
    have hnot : p ∉ S := fun h => (hs _ h).false
    have hh := ih (fun q hq => hS q (mem_insert_of_mem hq)) (b := p+1)
      (by omega) (fun q hq => hs q hq)
    push_cast at hh
    rw [prod_insert hnot]
    have hpr : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hb' : (0:ℝ) < b := by positivity
    have hb'' : (b:ℝ) ≤ p := by exact_mod_cast hbp
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    generalize (∏ x ∈ S, (1 + (x:ℝ)⁻¹) * ((x-1 : ℕ) / (x:ℝ))) = R at hh ⊢
    field_simp
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (b:ℝ) * (p-1) from
      mul_nonneg hb'.le (sub_nonneg.mpr hp1)), mul_le_mul_of_nonneg_left hb'' hpr.le]

lemma ratio {n : ℕ} (hn : 0 < n) :
    (n:ℝ) ≤ 2 * mass n.primeFactors * (n.totient : ℝ) := by
  have hf := ratio_factor (S := n.primeFactors) (fun _ hp => (Nat.mem_primeFactors.mp hp).1)
    (b := 2) le_rfl (fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le)
  rw [prod_mul_distrib, prod_div_distrib] at hf
  have hp : (0:ℝ) < ∏ p ∈ n.primeFactors, (p:ℝ) :=
    prod_pos fun p h => by exact_mod_cast (Nat.mem_primeFactors.mp h).1.pos
  have he := congrArg (fun x : ℕ => (x : ℝ)) (totient_mul_prod_primeFactors hn)
  push_cast at he
  unfold mass
  norm_num at hf
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc _ (n.totient : ℝ), he]
  field_simp at hf
  simp only [one_div] at hf
  linarith [mul_le_mul_of_nonneg_left hf (show (0:ℝ) ≤ n by positivity)]

lemma moment {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∑ T ∈ S.powerset, log (num T) * (num T : ℝ)⁻¹ = mass S * cost S := by
  induction S using Finset.induction with
  | empty => simp [num, mass, cost]
  | @insert p S hn ih =>
    have hp := hS p (mem_insert_self _ _)
    have hpr : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hs : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have eq : ∑ T ∈ S.powerset, log (num (insert p T)) * (num (insert p T) : ℝ)⁻¹ =
        (p:ℝ)⁻¹ * (log p * mass S + mass S * cost S) := by
      rw [← ih hs, ← mass_identity S, mul_sum, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro T hT
      have ht : p ∉ T := fun h => hn (mem_powerset.mp hT h)
      have hd : (0:ℝ) < num T := by exact_mod_cast num_pos hs hT
      rw [show num (insert p T) = p * num T from prod_insert ht, Nat.cast_mul,
        Real.log_mul hpr.ne' hd.ne', mul_inv_rev]
      ring
    rw [sum_powerset_insert hn, ih hs, eq, show mass (insert p S) = (1 + (p:ℝ)⁻¹) * mass S
      from prod_insert hn, show cost (insert p S) = log (p:ℝ) / (p+1) + cost S from sum_insert hn]
    field_simp
    ring

lemma mass_bound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {B : ℝ}
    (hB : 0 < B) (hc : cost S ≤ B) : mass S ≤ 2 + 4*B := by
  let L := ⌊exp (2*B)⌋₊
  let small := S.powerset.filter fun T => num T ≤ L
  have inj : Set.InjOn num (↑small : Set (Finset ℕ)) := by
    have inv : ∀ T ∈ small, (num T).primeFactors = T := by
      intro T hT
      exact Nat.primeFactors_prod fun p hp => hS p (mem_powerset.mp (mem_filter.mp hT).1 hp)
    intro s hs t ht he
    rw [← inv s hs, ← inv t ht, he]
  have sub : small.image num ⊆ Icc 1 L := by
    intro x hx
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨hT,hl⟩ := mem_filter.mp ht
    exact mem_Icc.mpr ⟨num_pos hS hT,hl⟩
  have hs : ∑ T ∈ small, (num T : ℝ)⁻¹ ≤ 1 + 2*B := by
    have hh := harmonic_floor_le_one_add_log (exp (2*B)) (one_le_exp (by positivity))
    rw [log_exp, harmonic_eq_sum_Icc] at hh
    push_cast at hh
    rw [← sum_image (f := fun x : ℕ => (x:ℝ)⁻¹) inj]
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans hh
  have h : 2*B*mass S ≤ 2*B*(∑ T ∈ small, (num T : ℝ)⁻¹) + mass S * cost S := by
    rw [← moment hS, ← mass_identity, mul_sum, mul_sum, show small = S.powerset.filter (fun T => num T ≤ L) from rfl, sum_filter,
      ← sum_add_distrib]
    apply sum_le_sum
    intro T hT
    split
    · exact le_add_of_nonneg_right (mul_nonneg (log_natCast_nonneg _) (by positivity))
    · rw [zero_add]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← log_exp (2*B)]
      apply log_le_log (exp_pos _)
      exact le_of_not_ge (fun h => by have : num T ≤ L := Nat.le_floor h; contradiction)
  have := mul_le_mul_of_nonneg_left hc (mass_pos S).le
  apply le_of_mul_le_mul_left _ hB
  linarith [mul_le_mul_of_nonneg_left hs hB.le]

end
end Erdos411.Mean
