import Erdos411.Main

namespace Erdos411.Search

open Nat

/-- Fail closed if there is insufficient recursion depth. -/
def sweep (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, l, w => w == 0 || (w == 1 && f l)
  | n+1, l, w => if w ≤ 1 then w == 0 || f l else
      sweep f n l (w/2) && sweep f n (l+w/2) (w-w/2)

lemma sweep_ok {f : ℕ → Bool} {n l w x : ℕ} (h : sweep f n l w = true)
    (lo : l ≤ x) (hi : x < l+w) : f x = true := by
  induction n generalizing l w with
  | zero =>
    simp only [sweep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with hw | ⟨hw, hf⟩
    · omega
    rwa [show x = l by omega]
  | succ n ih =>
    rw [sweep] at h
    split at h
    · simp only [Bool.or_eq_true, beq_iff_eq] at h
      rw [show x = l by omega]
      exact h.resolve_left (by omega)
    rw [Bool.and_eq_true] at h
    by_cases hx : x < l + w/2
    · exact ih h.1 lo hx
    · exact ih h.2 (by omega) (by omega)

def possible (x : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37].all fun d => x ≤ d || x % d != 0

lemma possible_prime {x : ℕ} (hx : x.Prime) : possible x = true := by
  unfold possible
  rw [List.all_eq_true]
  intro d hd
  have hd2 : 2 ≤ d := by fin_cases hd <;> decide
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  exact or_iff_not_imp_left.mpr fun hn h0 =>
    Nat.prime_def_lt'.mp hx |>.2 d hd2 (lt_of_not_ge hn) (Nat.dvd_of_mod_eq_zero h0)

/-- Only test for small prime factors once the linear equation for y has an integer solution. -/
def noMate (a b x : ℕ) : Bool :=
  let d := a-b
  let den := d*x-a
  let num := a*(x-1)+2
  (a*b+2*d) % den != 0 || num % den != 0 || num / den ≤ x ||
    !possible x || !possible (num / den)

lemma noMate_false {a b x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hlt : x < y)
    (he : a * ((x-1)*(y-1)) = b * (x*y) + 2) : noMate a b x = false := by
  have hl := hx.one_le
  have hr := hy.one_le
  have h1 : a*x*y = b*x*y + a*y + (a*(x-1)+2) := by
    zify [hl, hr] at he ⊢
    linarith
  have h2 : b*x+a < a*x := by
    by_contra! h
    have := Nat.mul_le_mul_right y h
    rw [add_mul] at this
    omega
  have hab : b < a := by
    by_contra! h
    have := Nat.mul_le_mul_right x h
    omega
  have den : (a-b)*x-a + (b*x+a) = a*x := by rw [Nat.sub_mul]; omega
  have hpos : 0 < (a-b)*x-a := by omega
  have hn : a*(x-1)+2 = ((a-b)*x-a)*y := by
    have ht := congrArg (· * y) den
    simp only [add_mul] at ht
    omega
  have hk : (a-b)*x-a ∣ a*b+2*(a-b) := by
    have h3 : a*b+2*(a-b) + ((a-b)*x-a)*a = ((a-b)*x-a)*y*(a-b) := by
      rw [← hn]
      zify [hl, hab.le, show a ≤ (a-b)*x by omega]
      ring
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp (h3 ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  simp only [noMate, Nat.mod_eq_zero_of_dvd hk, hn, Nat.mul_mod_right,
    Nat.mul_div_cancel_left _ hpos, possible_prime hx, possible_prime hy]
  simp [not_le.mpr hlt]

def group8 (f : ℕ → Bool) (x : ℕ) : Bool :=
  f x && f (x+1) && f (x+2) && f (x+3) && f (x+4) && f (x+5) && f (x+6) && f (x+7)

lemma group8_ok {f : ℕ → Bool} {x i : ℕ} (h : group8 f x = true)
    (hi : i < 8) : f (x+i) = true := by
  simp only [group8, Bool.and_eq_true] at h
  interval_cases i <;> tauto

def pairs (a b l capLo capHi : ℕ) : Bool :=
  let base := (max l (a/(a-b)+1))/6
  let stop := ((2*a+2)/(a-b))/6 + 1
  let block := fun i => noMate a b (6*i+1) && noMate a b (6*i+5)
  sweep (fun j => group8 block (base+8*j)) 32 capLo
    ((if capHi = 0 then (stop-base+7)/8 else min capHi ((stop-base+7)/8)) - capLo)

def clear (lo hi : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, l => pairs a b l lo hi
  | n+1, a, b, l =>
    let lower := max l (a/(a-b)+1)
    let top := ((n+3)*a+2)/(a-b)
    sweep (fun x => !possible x || Nat.gcd (a*(x-1)) (b*x) > 2 ||
      clear lo hi n (a*(x-1)) (b*x) (x+1)) 20 lower (top+1-lower)

end Erdos411.Search
