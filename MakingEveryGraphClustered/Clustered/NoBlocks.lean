import Clustered.MatrixRigidity

/-! Stages 1 and 2 of the no-blocks lemma for weighted finite matrices. The
three equalities supplied below are the constant error conditions for the
original partition and its fourth local move. -/
namespace Clustered.MatrixRigidity

def mark (B : α → Bool) (x : α) : Int := if B x then 1 else 0

def blockDegree (K : Kernel α) (B : α → Bool) (x : α) : Int :=
  K.integral (fun y => mark B y * K.M x y)

/-- Loss identities in one block of a putative optimal partition. The last
two are for the unassigned and assigned portions of the fourth move. -/
structure FourthMoveData (K : Kernel α) (B : α → Bool) (d : Int) : Prop where
  original : ∀ x, B x = true →
    K.degree x + K.scale*K.integral (mark B) - 2*blockDegree K B x = d
  unassigned : ∀ v x, B v = true → B x = true → K.M v x < K.scale → K.degree x = d
  assigned : ∀ v x, B v = true → B x = true → 0 < K.M v x →
    K.scale*K.degree x +
      K.integral (fun y => mark B y*K.M v y*(K.scale - 2*K.M x y)) = K.scale*d

private def FullRow (K : Kernel α) (B : α → Bool) (x : α) : Prop :=
  ∀ y, B y = true → K.M x y = K.scale

private theorem full_row_degree (K : Kernel α) (B : α → Bool) {x : α} (h : FullRow K B x) :
    blockDegree K B x = K.scale*K.integral (mark B) := by
  unfold blockDegree
  rw [← integral_mul]
  apply integral_congr
  intro y
  cases hy : B y <;> simp [mark, hy]
  exact h y hy

private theorem nonfull_degree (K : Kernel α) (B : α → Bool) (d : Int) (h : FourthMoveData K B d)
    (x : α) (hx : B x = true) (hn : ¬ FullRow K B x) :
    2*blockDegree K B x = K.scale*K.integral (mark B) := by
  classical
  have he : ∃ y, B y = true ∧ K.M x y ≠ K.scale := by
    apply Classical.byContradiction
    intro hh
    apply hn
    intro y hy
    by_cases eq : K.M x y = K.scale
    · exact eq
    · exact False.elim (hh ⟨y, hy, eq⟩)
  obtain ⟨y, hy, hxy⟩ := he
  have hb := K.bounded x y
  have hlt : K.M y x < K.scale := by rw [K.symm]; omega
  have h₁ := h.unassigned y x hy hx hlt
  have h₂ := h.original x hx
  omega

/-- Every block is internally complete, or its internal degree is exactly
half its total possible value at every atom in the block. This excludes
mixed blocks using the assigned part of O4. -/
theorem fourth_move_dichotomy (K : Kernel α) (B : α → Bool) (d : Int) (h : FourthMoveData K B d) :
    (∀ x, B x = true → ∀ y, B y = true → K.M x y = K.scale) ∨
    (∀ x, B x = true → 2*blockDegree K B x = K.scale*K.integral (mark B)) := by
  classical
  by_cases hc : ∃ x, B x = true ∧ FullRow K B x
  · obtain ⟨x, hx, full⟩ := hc
    left
    intro v hv
    by_cases hr : FullRow K B v
    · exact hr
    · have hb := nonfull_degree K B d h v hv hr
      have h₁ := h.original x hx
      rw [full_row_degree K B full] at h₁
      have hvx : K.M v x = K.scale := (K.symm v x).trans (full v hv)
      have h₂ := h.assigned v x hv hx (by rw [hvx]; exact K.scale_pos)
      have he : K.integral (fun y => mark B y*K.M v y*(K.scale - 2*K.M x y)) =
          (-K.scale)*blockDegree K B v := by
        unfold blockDegree
        rw [← integral_mul]
        apply integral_congr
        intro y
        cases hy : B y with
        | false => simp [mark, hy]
        | true =>
          simp only [mark, hy, if_true, Int.one_mul, full y hy]
          grind only
      rw [he] at h₂
      let Z := K.integral (mark B)
      have hz : 0 < Z := by
        have hl := le_sum_of_mem K.atoms (f := fun y => K.w y * mark B y)
          (fun y _ => Int.mul_nonneg (Int.le_of_lt (K.positive y))
            (by cases he : B y <;> simp [mark, he])) (K.covers x)
        change K.w x * mark B x ≤ Z at hl
        simp [mark, hx] at hl
        have := K.positive x
        omega
      change 2*blockDegree K B v = K.scale*Z at hb
      change K.degree x + K.scale*Z - 2*(K.scale*Z) = d at h₁
      have h₃ : K.degree x - blockDegree K B v = d := by
        apply Int.eq_of_mul_eq_mul_left (by have := K.scale_pos; omega : K.scale ≠ 0)
        calc
          _ = K.scale*K.degree x + (-K.scale)*blockDegree K B v := by grind only
          _ = _ := h₂
      have hp := Int.mul_pos K.scale_pos hz
      omega
  · right
    intro x hx
    exact nonfull_degree K B d h x hx (fun hf => hc ⟨x,hx,hf⟩)

/-- In the second case, dropping this block contributes zero to the
difference of editing costs. -/
theorem removable_form_zero (K : Kernel α) (B : α → Bool)
    (half : ∀ x, B x = true → 2*blockDegree K B x = K.scale*K.integral (mark B)) :
    K.form (mark B) (mark B) = 0 := by
  have hrow (x : α) : K.integral (fun y => (K.scale-2*K.M x y)*mark B x*mark B y) = 0 := by
    cases hx : B x with
    | false => simp [mark, hx, Kernel.integral]
    | true =>
      have he := half x hx
      have h : K.integral (fun y => (K.scale-2*K.M x y)*mark B x*mark B y) =
          K.scale*K.integral (mark B) - 2*blockDegree K B x := by
        unfold blockDegree
        rw [← integral_mul, ← integral_mul, ← integral_sub]
        apply integral_congr
        intro y
        have hm : mark B x = 1 := by simp [mark, hx]
        rw [hm]
        grind only
      omega
  simp only [Kernel.form, hrow]
  simp [Kernel.integral]

private theorem indicator_positive (K : Kernel α) (B : α → Bool) {x : α} (hx : B x = true) :
    0 < K.integral (mark B) := by
  have hle := le_sum_of_mem K.atoms (f := fun y => K.w y * mark B y)
    (fun y _ => Int.mul_nonneg (Int.le_of_lt (K.positive y)) (by cases h : B y <;> simp [mark, h]))
    (K.covers x)
  change K.w x * mark B x ≤ K.integral (mark B) at hle
  simp [mark, hx] at hle
  have := K.positive x
  omega

private def splitLeft (K : Kernel α) (B : α → Bool) (v x : α) := mark B x*K.M v x
private def splitRight (K : Kernel α) (B : α → Bool) (v x : α) := mark B x*(K.scale-K.M v x)

/-- On a clique block the bilinear cross term for the split factors as the
product of the weights of its two pieces times minus the scale. -/
private theorem split_clique_form (K : Kernel α) (B : α → Bool)
    (clique : ∀ x, B x = true → ∀ y, B y = true → K.M x y = K.scale) (v : α) :
    K.form (splitLeft K B v) (splitRight K B v) =
      (-K.scale)*K.integral (splitLeft K B v)*K.integral (splitRight K B v) := by
  unfold Kernel.form
  calc
    _ = K.integral (fun x => ((-K.scale)*K.integral (splitRight K B v))*splitLeft K B v x) := by
      apply integral_congr
      intro x
      calc
        _ = K.integral (fun y => ((-K.scale)*splitLeft K B v x)*splitRight K B v y) := by
          apply integral_congr
          intro y
          cases hx : B x <;> cases hy : B y <;> simp [splitLeft, splitRight, mark, hx, hy]
          rw [clique x hx y hy]
          grind only
        _ = _ := by rw [integral_mul]; grind only
    _ = _ := by rw [integral_mul]; grind only

/-- When the split of a clique block is neutral, a vertex outside is
either adjacent to its entire block with probability one, or sends zero
weight into the whole block. -/
theorem clique_split_all_or_none (K : Kernel α) (B : α → Bool)
    (clique : ∀ x, B x = true → ∀ y, B y = true → K.M x y = K.scale)
    (v : α) (hs : K.form (fun x => mark B x*K.M v x)
      (fun x => mark B x*(K.scale-K.M v x)) = 0) :
    (∀ x, B x = true → K.M v x = 0) ∨ (∀ x, B x = true → K.M v x = K.scale) := by
  change K.form (splitLeft K B v) (splitRight K B v) = 0 at hs
  rw [split_clique_form K B clique] at hs
  rcases Int.mul_eq_zero.mp hs with h | h
  · rcases Int.mul_eq_zero.mp h with h | h
    · have := K.scale_pos; omega
    · left
      intro x hx
      have hf (i : α) : 0 ≤ splitLeft K B v i := by
        cases hb : B i <;> simp [splitLeft, mark, hb, K.nonneg]
      have hh := zero_of_integral_zero K hf (Int.le_of_eq h) x
      simpa [splitLeft, mark, hx] using hh
  · right
    intro x hx
    have hf (i : α) : 0 ≤ splitRight K B v i := by
      cases hb : B i
      · simp [splitRight, mark, hb]
      · simpa [splitRight, mark, hb] using Int.sub_nonneg_of_le (K.bounded v i)
    have hh := zero_of_integral_zero K hf (Int.le_of_eq h) x
    simp [splitRight, mark, hx] at hh
    omega

/-- The neutral comparison of O1 and O2 excludes a clique block containing
any point of positive external degree, once O3 is neutral on external
splits. Together with the dichotomy this is Stage 3 of the no-blocks
argument, conditional on the stated neutralities after dropping blocks. -/
theorem clique_block_no_external_degree (K : Kernel α) (B : α → Bool)
    (clique : ∀ x, B x = true → ∀ y, B y = true → K.M x y = K.scale)
    (split : ∀ z, B z = false → K.form (fun x => mark B x*K.M z x)
      (fun x => mark B x*(K.scale-K.M z x)) = 0)
    (v : α) (hv : B v = true)
    (merge : K.form (mark B) (fun y => if B y then 0 else K.M v y) = 0) :
    K.integral (fun y => if B y then 0 else K.M v y) = 0 := by
  let ext := fun y => if B y then (0 : Int) else K.M v y
  have hpoint (x y : α) : (K.scale-2*K.M x y)*mark B x*ext y =
      (-K.scale)*mark B x*ext y := by
    cases hx : B x with
    | false => simp [mark, hx]
    | true =>
      cases hy : B y with
      | true => simp [ext, hy]
      | false =>
        obtain h | h := clique_split_all_or_none K B clique y (split y hy)
        · have he : K.M v y = 0 := (K.symm v y).trans (h v hv)
          simp [ext, hy, he]
        · have he : K.M x y = K.scale := (K.symm x y).trans (h x hx)
          rw [he]
          grind only
  have hh : K.form (mark B) ext = ((-K.scale)*K.integral ext)*K.integral (mark B) := by
    unfold Kernel.form
    rw [← integral_mul]
    apply integral_congr
    intro x
    calc
      _ = K.integral (fun y => ((-K.scale)*mark B x)*ext y) := integral_congr K (hpoint x)
      _ = _ := by rw [integral_mul]; grind only
  change K.form (mark B) ext = 0 at merge
  rw [hh] at merge
  rcases Int.mul_eq_zero.mp merge with h | h
  · rcases Int.mul_eq_zero.mp h with h | h
    · have := K.scale_pos; omega
    · exact h
  · have := indicator_positive K B hv; omega

end Clustered.MatrixRigidity
