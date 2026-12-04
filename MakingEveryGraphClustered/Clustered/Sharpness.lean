import Clustered.Sum
import Clustered.Local
import Clustered.Unordered

/-! Alternating Walsh matrices and their loopless graph. Each vertex is a word
of length k over the four vectors of F₂². The four-by-four base matrix has
entries (-1) raised to the alternating bilinear product. -/

namespace Clustered.Sharp

inductive Tag where
  | zero | a | b | ab
  deriving DecidableEq, Repr

inductive Word : Nat → Type where
  | nil : Word 0
  | cons {k : Nat} (s : Tag) (u : Word k) : Word (k+1)
  deriving DecidableEq, Repr

def vertices : (k : Nat) → List (Word k)
  | 0 => [.nil]
  | k+1 =>
    let xs := vertices k
    xs.map (.cons .zero) ++ xs.map (.cons .a) ++ xs.map (.cons .b) ++ xs.map (.cons .ab)

def origin : (k : Nat) → Word k
  | 0 => .nil
  | k+1 => .cons .zero (origin k)

def base (s t : Tag) : Int := if s = .zero ∨ t = .zero ∨ s = t then 1 else -1

def H {k : Nat} (x y : Word k) : Int :=
  match x, y with
  | .nil, .nil => 1
  | .cons s u, .cons t v => base s t * H u v

def edge {k : Nat} (x y : Word k) : Bool := decide (H x y = -1)

theorem Hsign {k : Nat} (x y : Word k) : H x y = 1 ∨ H x y = -1 := by
  induction x with
  | nil => cases y; decide
  | cons s x ih =>
    cases y with
    | cons t y =>
      rcases ih y with h | h <;> cases s <;> cases t <;> simp [H, h, base]

theorem Hsymm {k : Nat} (x y : Word k) : H x y = H y x := by
  induction x with
  | nil => cases y; rfl
  | cons s x ih =>
    cases y with
    | cons t y =>
      have ht : base s t = base t s := by cases s <;> cases t <;> decide
      simp [H, ht, ih]

@[simp] theorem Hdiag {k : Nat} (x : Word k) : H x x = 1 := by
  induction x <;> simp_all [H, base]

@[simp] theorem Horigin {k : Nat} (x : Word k) : H x (origin k) = 1 := by
  induction x <;> simp_all [H, base, origin]

theorem edge_symm {k : Nat} (x y : Word k) : edge x y = edge y x := by simp [edge, Hsymm x y]
@[simp] theorem edge_self {k : Nat} (x : Word k) : edge x x = false := by simp [edge]

theorem length_vertices (k : Nat) : (vertices k).length = 4 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => simp [vertices, ih, Nat.pow_succ]; omega

theorem complete {k : Nat} (x : Word k) : x ∈ vertices k := by
  induction x with
  | nil => decide
  | cons s x ih => cases s <;> simp [vertices, ih]

theorem nodup (k : Nat) : (vertices k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hm (t : Tag) : ((vertices k).map (Word.cons t)).Nodup := by
      apply ih.map
      intro x y h
      intro hh
      exact h (Word.cons.inj hh).2
    simp only [vertices, List.nodup_append, hm, true_and, List.mem_append, List.mem_map]
    grind

private theorem sum_map (xs : List α) (f : α → β) (g : β → Int) :
    sum (xs.map f) g = sum xs (fun x => g (f x)) := by
  induction xs <;> simp_all

private theorem sum_append (xs ys : List α) (f : α → Int) :
    sum (xs ++ ys) f = sum xs f + sum ys f := by
  induction xs <;> simp_all [Int.add_assoc]

/-- Row orthogonality of the alternating Walsh matrix. -/
theorem orthogonal {k : Nat} (x y : Word k) :
    sum (vertices k) (fun z => H x z * H y z) = if x = y then (4 : Int)^k else 0 := by
  induction x with
  | nil => cases y; decide
  | @cons k s x ih =>
    cases y with
    | cons t y =>
      have hp (d : Tag) :
          sum (vertices k) (fun z => H (.cons s x) (.cons d z) * H (.cons t y) (.cons d z)) =
            (base s d * base t d) * (if x = y then (4:Int)^k else 0) := by
        rw [← ih y, ← sum_mul_left]
        apply sum_congr
        intro z _
        simp only [H]
        grind
      simp only [vertices, sum_append, sum_map, hp]
      cases s <;> cases t <;> by_cases h : x = y <;>
        simp [base, h, Int.pow_succ] <;> omega

theorem rowSum {k : Nat} (x : Word k) :
    sum (vertices k) (H x) = if x = origin k then (4 : Int)^k else 0 := by
  have h := orthogonal x (origin k)
  simpa [Hsymm (origin k)] using h

theorem totalMatrix (k : Nat) :
    sum (vertices k) (fun x => sum (vertices k) (H x)) = (4 : Int)^k := by
  simp only [rowSum]
  calc
    _ = sum (vertices k) (fun x => if origin k = x then (4:Int)^k else 0) := by
      apply sum_congr
      intro x _
      simp only [eq_comm (a := x) (b := origin k)]
    _ = _ := by rw [sum_filter_eq (vertices k) (nodup k) (origin k) (fun _ => (4:Int)^k)]; simp [complete]

def transform {k : Nat} (f : Word k → Int) (x : Word k) : Int :=
  sum (vertices k) (fun y => H x y * f y)

/-- Parseval's identity, derived from row orthogonality. -/
theorem parseval {k : Nat} (f : Word k → Int) :
    sum (vertices k) (fun x => transform f x * transform f x) =
      (4:Int)^k * sum (vertices k) (fun y => f y * f y) := by
  let X := vertices k
  have hc (y z : Word k) : sum X (fun x => H x y * H x z) =
      if y = z then (4:Int)^k else 0 := by
    rw [← orthogonal y z]
    apply sum_congr
    intro x _
    rw [Hsymm x y, Hsymm x z]
  calc
    _ = sum X (fun x => sum X (fun y => sum X (fun z =>
          H x y * H x z * (f y * f z)))) := by
      apply sum_congr
      intro x _
      simp only [transform, ← sum_mul_right, ← sum_mul_left]
      apply sum_congr
      intro y _
      apply sum_congr
      intro z _
      grind
    _ = sum X (fun y => sum X (fun z => sum X (fun x =>
          H x y * H x z * (f y * f z)))) := by
      rw [sum_swap X X]
      apply sum_congr
      intro y _
      exact sum_swap X X _
    _ = sum X (fun y => sum X (fun z =>
        if y = z then (4:Int)^k * (f y * f y) else 0)) := by
      apply sum_congr
      intro y _
      apply sum_congr
      intro z _
      rw [sum_mul_right, hc]
      split <;> simp_all
    _ = _ := by
      rw [← sum_mul_left]
      apply sum_congr
      intro y hy
      have h := sum_filter_eq X (nodup k) y (fun _ => (4:Int)^k * (f y * f y))
      simpa [hy] using h

theorem square_order (k : Nat) : (2:Int)^k * 2^k = (4:Int)^k := by
  induction k with
  | zero => decide
  | succ k ih => simp only [Int.pow_succ]; grind

/-- One-sided spectral bound, in the direction needed for the minimum edit. -/
theorem spectral_lower {k : Nat} (f : Word k → Int) :
    -((2:Int)^k * sum (vertices k) (fun x => f x * f x)) ≤
      sum (vertices k) (fun x => sum (vertices k) (fun y => f x * H x y * f y)) := by
  let X := vertices k
  let r := (2:Int)^k
  have hr : 0 < r := Int.pow_pos (by decide : 0 < (2:Int))
  have hsq := sum_nonneg X (f := fun x => (r*f x + transform f x) * (r*f x + transform f x))
    (fun x _ => by let t := r*f x + transform f x; change 0 ≤ t*t; by_cases ht : 0 ≤ t; exact Int.mul_nonneg ht ht; exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega))
  have he : sum X (fun x => (r*f x + transform f x) * (r*f x + transform f x)) =
      r*r*sum X (fun x => f x * f x) +
      (2*r) * sum X (fun x => f x * transform f x) + sum X (fun x => transform f x * transform f x) := by
    rw [← sum_mul_left, ← sum_mul_left, ← sum_add, ← sum_add]
    apply sum_congr
    intro x _
    grind
  rw [he, parseval, ← square_order] at hsq
  have hinner : sum X (fun x => sum X (fun y => f x * H x y * f y)) =
      sum X (fun x => f x * transform f x) := by
    apply sum_congr
    intro x _
    unfold transform
    rw [← sum_mul_left]
    apply sum_congr
    intro y _
    grind
  rw [hinner]
  change 0 ≤ r*r*_ + (2*r)*_ + (r*r)*_ at hsq
  let A := sum X (fun x => f x * f x)
  let B := sum X (fun x => f x * transform f x)
  change -(r*A) ≤ B
  have he' : 0 ≤ (2*r) * (r*A+B) := by
    have ht : (2*r)*(r*A+B) = r*r*A + 2*r*B + r*r*A := by grind
    rw [ht]
    exact hsq
  have hh : 0 < 2*r := by omega
  apply Classical.byContradiction
  intro hn
  have hm : (2*r)*(r*A+B) < 0 := Int.mul_neg_of_pos_of_neg hh (by omega)
  omega

end Clustered.Sharp
