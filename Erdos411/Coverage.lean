import Erdos411.Search

namespace Erdos411.Search

open Nat

/-- At most one reciprocal of the minimum is lost for each factor. -/
lemma loss {x : ℕ} {L : List ℕ} (h : ∀ q ∈ L, x ≤ q) :
    x * L.prod ≤ x * (L.map (· - 1)).prod + L.length * L.prod := by
  induction L with
  | nil => simp
  | cons q L ih =>
    have hq := h q (by simp)
    have hi := Nat.mul_le_mul_left q (ih fun t ht => h t (by simp [ht]))
    have he := Nat.mul_le_mul hq (list_prod_pred_le_prod L)
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    by_cases hz : q = 0
    · simp [hz]
    have eq : q * (x * (L.map (· - 1)).prod) =
        x * ((q - 1) * (L.map (· - 1)).prod) + x * (L.map (· - 1)).prod := by
      zify [show 1 ≤ q by omega]
      ring
    linarith

lemma strict {a b : ℕ} {L : List ℕ}
    (h : a * (L.map (· - 1)).prod = b * L.prod + 2) : b < a := by
  by_contra! hle
  have := Nat.mul_le_mul hle (list_prod_pred_le_prod L)
  omega

lemma gcd_bound {a b : ℕ} {L : List ℕ}
    (h : a * (L.map (· - 1)).prod = b * L.prod + 2) : Nat.gcd a b ≤ 2 := by
  have ha := dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) (L.map (· - 1)).prod
  rw [h] at ha
  exact Nat.le_of_dvd (by decide)
    ((Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) _)).mp ha)

lemma bounds {a b x : ℕ} {L : List ℕ} (hx : 5 ≤ x)
    (hmin : ∀ q ∈ L, x < q)
    (he : a * ((x::L).map (· - 1)).prod = b * (x::L).prod + 2) :
    a/(a-b)+1 ≤ x ∧ x ≤ ((L.length+1)*a+2)/(a-b) := by
  have hab := strict he
  have hd : 0 < a-b := by omega
  constructor
  · have hs : b*x < a*(x-1) := by
      apply strict (L := L)
      simpa only [List.map_cons, List.prod_cons, mul_assoc] using he
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    zify [show 1 ≤ x by omega, hab.le] at hs ⊢
    linarith
  · have hp := list_prod_ge_of_pos_tail (S := L) fun q hq => by
      have := hmin q hq
      omega
    have hxp : x ≤ (x::L).prod := Nat.le_mul_of_pos_right _ hp
    have hu := loss (L := x::L) (x := x) (by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact le_rfl
      · exact (hmin q hq).le)
    have hh := Nat.mul_le_mul_left a hu
    rw [List.length_cons, mul_add, mul_left_comm a x (List.map (· - 1) (x::L)).prod, he] at hh
    apply (Nat.le_div_iff_mul_le hd).mpr
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (x::L).prod by omega)
    rw [Nat.mul_sub, Nat.sub_mul, Nat.sub_le_iff_le_add]
    linarith

private lemma group_cover {f : ℕ → Bool} {x lo hi base stop depth : ℕ}
    (hb : base ≤ x/6) (hs : x/6 < stop)
    (hc : 6*(x/6)+1 = x ∨ 6*(x/6)+5 = x) (hf : f x = false)
    (hlo : lo ≤ (x/6-base)/8) (hhi : (x/6-base)/8 < hi ∨ hi = 0)
    (H : sweep (fun k => group8 (fun i => f (6*i+1) && f (6*i+5)) (base+8*k)) depth lo
      ((if hi = 0 then (stop-base+7)/8 else min hi ((stop-base+7)/8)) - lo) = true) : False := by
  let t := (x/6-base)/8
  let j := (x/6-base)%8
  have hj : j < 8 := Nat.mod_lt _ (by decide)
  have heq : base+8*t+j = x/6 := by unfold t j; omega
  have htop : t < lo + ((if hi = 0 then (stop-base+7)/8 else min hi ((stop-base+7)/8)) - lo) := by
    unfold t
    split <;> omega
  have hgroup := sweep_ok H hlo htop
  have hblock := group8_ok hgroup hj
  change (f (6*(base+8*t+j)+1) && f (6*(base+8*t+j)+5)) = true at hblock
  rw [heq, Bool.and_eq_true] at hblock
  rcases hc with h | h
  · exact Bool.false_ne_true (hf.symm.trans (h ▸ hblock.1))
  · exact Bool.false_ne_true (hf.symm.trans (h ▸ hblock.2))

lemma pairs_cover {a b l x y : ℕ} (hx : x.Prime) (hy : y.Prime) (h5 : 5 ≤ x)
    (hlt : x < y) (hl : l ≤ x)
    (he : a * ((x-1)*(y-1)) = b * (x*y) + 2) :
    ∃ t : ℕ, ∀ lo hi, lo ≤ t → (t < hi ∨ hi = 0) → pairs a b l lo hi ≠ true := by
  have hb := bounds (a := a) (b := b) (L := [y]) h5 (by simpa using hlt)
    (by simpa using he)
  simp only [List.length_cons, List.length_nil] at hb
  have h2 := Nat.prime_def_lt'.mp hx |>.2 2 (by decide) (by omega)
  have h3 := Nat.prime_def_lt'.mp hx |>.2 3 (by decide) (by omega)
  have hc : 6*(x/6)+1 = x ∨ 6*(x/6)+5 = x := by omega
  change _ ∧ x ≤ (2*a+2)/(a-b) at hb
  have hb0 : (max l (a/(a-b)+1))/6 ≤ x/6 := Nat.div_le_div_right (max_le hl hb.1)
  have hs : x/6 < ((2*a+2)/(a-b))/6+1 := Nat.succ_le_succ (Nat.div_le_div_right hb.2)
  exact ⟨(x/6-(max l (a/(a-b)+1))/6)/8, fun lo hi hlo hhi H =>
    group_cover (depth := 32) hb0 hs hc (noMate_false hx hy hlt he) hlo hhi H⟩

/-- Every solution lies in one terminal block. Any slice covering that block must fail. -/
theorem coverage {L : List ℕ} {n a b l : ℕ}
    (hlen : L.length = n + 2) (hs : L.Pairwise (· < ·))
    (hp : ∀ q ∈ L, q.Prime ∧ 5 ≤ q ∧ l ≤ q)
    (he : a * (L.map (· - 1)).prod = b * L.prod + 2) :
    ∃ t : ℕ, ∀ lo hi, lo ≤ t → (t < hi ∨ hi = 0) → clear lo hi n a b l ≠ true := by
  induction n generalizing L a b l with
  | zero =>
    match L with
    | [x,y] =>
      have hx := hp x (by simp)
      have hy := hp y (by simp)
      have hxy := (List.pairwise_cons.mp hs).1 y (by simp)
      exact pairs_cover hx.1 hy.1 hx.2.1 hxy hx.2.2 (by simpa using he)
    | [] | [_] | _::_::_::_ => simp at hlen
  | succ n ih =>
    cases L with
    | nil => simp at hlen
    | cons x L =>
      obtain ⟨hx,h5,hl⟩ := hp x (by simp)
      obtain ⟨hmin,hs'⟩ := List.pairwise_cons.mp hs
      have hb := bounds h5 hmin he
      simp only [List.length_cons] at hlen
      have hlen' : L.length = n+2 := by omega
      have he' : a*(x-1)*(L.map (· - 1)).prod = b*x*L.prod + 2 := by
        simpa only [List.map_cons, List.prod_cons, mul_assoc] using he
      have hg := gcd_bound he'
      obtain ⟨t, ht⟩ := ih (a := a*(x-1)) (b := b*x) (l := x+1) hlen' hs'
        (fun q hq => ⟨(hp q (by simp [hq])).1, (hp q (by simp [hq])).2.1, hmin q hq⟩) he'
      refine ⟨t, fun lo hi hlo hhi H => ?_⟩
      rw [clear] at H
      generalize (20 : ℕ) = depth at H
      rw [hlen', show n+2+1 = n+3 by omega] at hb
      have hlow := max_le hl hb.1
      have hh := sweep_ok H hlow (by omega)
      simp [possible_prime hx, not_lt.mpr hg, ht lo hi hlo hhi] at hh

end Erdos411.Search
