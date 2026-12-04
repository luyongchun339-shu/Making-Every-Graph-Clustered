import Clustered.Cut

/-! The random-sign estimate for cut continuity of the edit distance. Each
sign assignment is enumerated, giving a finite proof without probability
axioms. The diagonal correction for loopless finite graphs is explicit. -/
namespace Clustered.Cut

private def sgn (b : Bool) : Int := if b then 1 else -1

private def signs : List Nat → List (Nat → Bool)
  | [] => [fun _ => false]
  | a :: rest =>
    (signs rest).map (fun f z => if z = a then true else f z) ++
    (signs rest).map (fun f z => if z = a then false else f z)

private theorem sum_map' (xs : List α) (f : α → β) (g : β → Int) :
    sum (xs.map f) g = sum xs (fun i => g (f i)) := by
  induction xs <;> simp_all

private theorem sum_append' (xs ys : List α) (f : α → Int) :
    sum (xs ++ ys) f = sum xs f + sum ys f := by
  induction xs <;> simp_all <;> omega

private theorem signs_pos (xs : List Nat) : 0 < (signs xs).length := by
  induction xs <;> simp_all [signs] <;> omega

private theorem orthogonal (ls : List Nat) (a b : Nat) (ha : a ∈ ls) (hb : b ∈ ls) :
    sum (signs ls) (fun f => sgn (f a) * sgn (f b)) =
      if a = b then ((signs ls).length : Int) else 0 := by
  induction ls with
  | nil => simp at ha
  | cons k ks ih =>
    by_cases hab : a = b
    · subst b
      have h (f : Nat → Bool) : sgn (f a) * sgn (f a) = 1 := by cases f a <;> rfl
      simp [h, sum_const]
    · by_cases hak : a = k
      · subst k
        have hbk := Ne.symm hab
        simp only [signs, sum_append', sum_map', ite_true, if_neg hbk, if_neg hab]
        rw [← sum_add]
        rw [show (fun f : Nat → Bool => sgn true * sgn (f b) + sgn false * sgn (f b)) =
          (fun _ => 0) by funext f; cases f b <;> rfl]
        exact sum_zero _
      · by_cases hbk : b = k
        · subst k
          simp only [signs, sum_append', sum_map', if_neg hak, ite_true]
          rw [← sum_add]
          rw [show (fun f : Nat → Bool => sgn (f a) * sgn true + sgn (f a) * sgn false) =
            (fun _ => 0) by funext f; cases f a <;> rfl]
          exact sum_zero _
        · have h := ih (by simpa [hak] using ha) (by simpa [hbk] using hb)
          simp [signs, sum_append', sum_map', hak, hbk, hab] at h ⊢
          omega

private theorem signed_bound (xs : List α) (D : α → α → Int) {r : Int}
    (hc : Close xs D r) (s : α → Bool) :
    let z := sum₂ xs (fun x y => D x y * (sgn (s x) * sgn (s y)))
    (-4*r ≤ z ∧ z ≤ 4*r) := by
  let t := fun x => !(s x)
  have h₁ := hc s s
  have h₂ := hc t t
  have h₃ := hc s t
  have h₄ := hc t s
  have he : sum₂ xs (fun x y => D x y * (sgn (s x) * sgn (s y))) =
      rect xs D s s + rect xs D t t - rect xs D s t - rect xs D t s := by
    simp only [rect, sum₂, ← sum_sub, ← sum_add]
    apply sum_congr
    intro x _
    apply sum_congr
    intro y _
    dsimp [t]
    by_cases hx : s x = true <;> by_cases hy : s y = true <;> simp_all [sgn]
  dsimp only
  rw [he]
  omega

/-- The same-block restriction of a signed matrix is controlled uniformly
over every partition, independently of its number of nonempty parts. -/
theorem partition_bound (xs : List α) (D : α → α → Int) {r : Int}
    (hc : Close xs D r) (b : α → Nat) :
    let z := sum₂ xs (fun x y => if b x = b y then D x y else 0)
    (-4*r ≤ z ∧ z ≤ 4*r) := by
  let labels := xs.map b
  let ss := signs labels
  let score (f : Nat → Bool) := sum₂ xs (fun x y => D x y * (sgn (f (b x)) * sgn (f (b y))))
  let z := sum₂ xs (fun x y => if b x = b y then D x y else 0)
  have hz : sum ss score = (ss.length : Int) * z := by
    unfold score z sum₂
    rw [sum_swap]
    simp only [← sum_mul_left]
    apply sum_congr
    intro x hx
    rw [sum_swap]
    apply sum_congr
    intro y hy
    rw [sum_mul_left]
    have h := orthogonal labels (b x) (b y) (List.mem_map_of_mem hx) (List.mem_map_of_mem hy)
    change sum ss _ = _ at h
    rw [h]
    split <;> simp_all [ss, Int.mul_comm]
  have hp : 0 < (ss.length : Int) := Int.natCast_pos.mpr (signs_pos labels)
  have h := sum_bounds ss score (4*r) (fun f _ => by
    have h := signed_bound xs D hc (fun x => f (b x))
    change -4*r ≤ score f ∧ score f ≤ 4*r at h
    omega)
  rw [hz] at h
  change -4*r ≤ z ∧ z ≤ 4*r
  constructor
  · apply Int.le_of_mul_le_mul_left _ hp
    grind
  · apply Int.le_of_mul_le_mul_left _ hp
    exact h.2


private theorem diag_sum (xs : List α) [DecidableEq α] (hn : xs.Nodup) :
    sum₂ xs (fun x y => if x = y then (1 : Int) else 0) = xs.length := by
  unfold sum₂
  apply Eq.trans (b := sum xs (fun _ => 1))
  · apply sum_congr
    intro x hx
    simpa [hx] using (sum_filter_eq xs hn x (fun _ => 1))
  · simp [sum_const]

/-- Comparison with any half-density block model on the same vertices.
The numerator of its edit distance on the scale 4 n² is `sum₂ xs (cell b)`.
Under cut discrepancy `e` for the doubled kernels, the graph's edit
distance on this scale lies between the model value minus `9e + 2n`
and the model value plus `e`. -/
theorem tau_cut [DecidableEq β] (G : Graph n) (b : Fin n → β) (e : Int)
    (hc : Close (List.finRange n) (fun x y => 2 * bit (G.edge x y) - cell b x y) e) :
    -(9*e + 2*(n : Int)) ≤ 4*(G.tau : Int) - sum₂ (List.finRange n) (cell b) ∧
    4*(G.tau : Int) - sum₂ (List.finRange n) (cell b) ≤ e := by
  let xs := List.finRange n
  let D := fun x y => 2 * bit (G.edge x y) - cell b x y
  have hfull := hc (fun _ => true) (fun _ => true)
  change -e ≤ rect xs D (fun _ => true) (fun _ => true) ∧ _ ≤ e at hfull
  simp only [rect, Bool.true_and, ite_true, eq_self] at hfull
  change -e ≤ sum₂ xs D ∧ sum₂ xs D ≤ e at hfull
  have hdiag : sum₂ xs (fun x y => if x = y then (1 : Int) else 0) = n := by
    simp [xs, diag_sum _ (vertices_nodup n)]
  let f := G.optimum
  let diag := fun x y : Fin n => if x = y then (1 : Int) else 0
  let sub := fun x y => if f x = f y then D x y else 0
  have hi := partition_bound xs D hc f
  change -4 * e ≤ sum₂ xs sub ∧ sum₂ xs sub ≤ 4 * e at hi
  have hpair (x y : Fin n) : cell b x y + D x y - 2 * sub x y - 2 * diag x y ≤
      2 * pairError G.edge f x y := by
    by_cases hxy : x = y
    · subst y
      simp [D, sub, diag, G.loopless, cell]
    · by_cases hf : f x = f y <;> by_cases hb : b x = b y <;> cases he : G.edge x y <;>
        simp [D, sub, diag, pairError, cell, hxy, hf, hb, he, bit] <;> decide
  have hbound : sum₂ xs (fun x y => cell b x y + D x y - 2 * sub x y - 2 * diag x y) ≤
      sum₂ xs (fun x y => 2 * pairError G.edge f x y) :=
    sum_mono xs (fun x _ => sum_mono xs (fun y _ => hpair x y))
  change sum₂ xs diag = _ at hdiag
  have ho : sum₂ xs (pairError G.edge f) = 2 * (G.tau : Int) := G.ordered_cost _
  simp only [sum₂, sum_sub, sum_add, sum_mul_left] at hbound hfull hi hdiag ho ⊢
  constructor
  · change -(9*e + 2*(n : Int)) ≤ 4*(G.tau : Int) - sum xs (fun x => sum xs (cell b x))
    omega
  · have he (x y : Fin n) : pairError G.edge Fin.val x y = bit (G.edge x y) := by
      by_cases h : x = y
      · subst y; simp [G.loopless]
      · have hh : x.val ≠ y.val := fun he => h (Fin.ext he)
        cases hE : G.edge x y <;> simp [pairError, h, hh, hE]
    have hh := G.ordered_cost Fin.val
    have ht := G.tau_le Fin.val
    have hd : sum₂ xs D = 2 * sum₂ xs (fun x y => bit (G.edge x y)) - sum₂ xs (cell b) := by
      simp only [D, sum₂, sum_mul_left, sum_sub]
    simp only [sum₂, xs] at hd hfull
    simp only [show pairError G.edge Fin.val = (fun x y => bit (G.edge x y)) by
      funext a c; exact he a c] at hh
    omega

end Clustered.Cut
