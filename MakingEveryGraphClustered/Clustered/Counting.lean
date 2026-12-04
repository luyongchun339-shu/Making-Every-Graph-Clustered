import Clustered.Sum

/-! Sum the local identity over ordered triples. Ordered sums avoid any choice
of ordering on the vertex type. Repeated vertices give the internal-error
term in the identity. -/

namespace Clustered

def sum₂ (xs : List α) (f : α → α → Int) : Int :=
  sum xs (fun x => sum xs (f x))

def sum₃ (xs : List α) (f : α → α → α → Int) : Int :=
  sum xs (fun x => sum₂ xs (f x))

theorem sum₃_congr (xs : List α) {f g : α → α → α → Int}
    (h : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs, f x y z = g x y z) :
    sum₃ xs f = sum₃ xs g := by
  exact sum_congr xs (fun x hx => sum_congr xs (fun y hy =>
    sum_congr xs (fun z hz => h x hx y hy z hz)))

theorem sum₃_rotate (xs : List α) (f : α → α → α → Int) :
    sum₃ xs (fun x y z => f y z x) = sum₃ xs f := by
  unfold sum₃ sum₂
  calc
    _ = sum xs (fun y => sum xs (fun x => sum xs (fun z => f y z x))) := sum_swap .. 
    _ = _ := sum_congr xs (fun y _ => sum_swap xs xs (fun x z => f y z x))

private def cyclic (f : α → α → α → Int) (x y z : α) : Int :=
  f x y z + f y z x + f z x y

private theorem sum₃_cyclic (xs : List α) (f : α → α → α → Int) :
    sum₃ xs (cyclic f) = 3 * sum₃ xs f := by
  have h₁ := sum₃_rotate xs f
  have h₂ := sum₃_rotate xs (fun x y z => f y z x)
  change sum₃ xs (fun x y z => f x y z + f y z x + f z x y) = _
  simp only [sum₃, sum₂, sum_add] at h₁ h₂ ⊢
  omega

theorem sum₃_wedges (xs : List α) (d : α → α → Int) :
    sum₃ xs (fun x y z => d x y * d x z) = sum xs (fun x => sum xs (d x) * sum xs (d x)) := by
  simp only [sum₃, sum₂, sum_mul_left, sum_mul_right]

theorem sum₃_diagonal [DecidableEq α] (xs : List α) (hxs : xs.Nodup)
    (u : α → α → Int) :
    sum₃ xs (fun x y z => if y = z then u x y else 0) = sum₂ xs u := by
  apply sum_congr
  intro x _
  apply sum_congr
  intro y hy
  calc
    _ = sum xs (fun z => if y = z then u x z else 0) := by
      apply sum_congr
      intro z _
      split <;> simp_all
    _ = _ := by simp [sum_filter_eq xs hxs, hy]

/-- Integers in this identity count ordered tuples. Dividing by six and
using the two orientations of each unordered pair gives the manuscript's
identity with coefficient `-2a` on its right-hand side. -/
theorem sum_accounting [DecidableEq α] (xs : List α) (hxs : xs.Nodup)
    (A H : α → α → α → Int) (d u : α → α → Int)
    (h : ∀ x y z,
      (A x y z + A y z x + A z x y) +
        2 * (d x y * d x z + d y z * d y x + d z x * d z y) +
        2 * ((if y = z then u x y else 0) + (if z = x then u y z else 0) +
          (if x = y then u z x else 0)) = 4 * H x y z) :
    3 * sum₃ xs A + 6 * sum xs (fun x => sum xs (d x) * sum xs (d x)) +
      6 * sum₂ xs u = 4 * sum₃ xs H := by
  let w := fun x y z => d x y * d x z
  let i := fun x y z => if y = z then u x y else 0
  have hg : sum₃ xs (fun x y z => cyclic A x y z + 2 * cyclic w x y z + 2 * cyclic i x y z) =
      sum₃ xs (fun x y z => 4 * H x y z) := sum₃_congr xs (fun x _ y _ z _ => h x y z)
  have hA := sum₃_cyclic xs A
  have hw := sum₃_cyclic xs w
  have hu := sum₃_cyclic xs i
  have hw' := sum₃_wedges xs d
  have hu' := sum₃_diagonal xs hxs u
  change sum₃ xs w = _ at hw'
  change sum₃ xs i = _ at hu'
  simp only [sum₃, sum₂, sum_add, sum_mul_left] at hg
  simp only [sum₃, sum₂] at hA hw hu hw' hu' ⊢
  omega

/-- The manuscript's variance decomposition in integral form. The first
quantity is six times the ordered-count normalization of its left side.
The sum of squared pairwise degree differences replaces the centered degree
sum and avoids division even for an empty vertex list. -/
theorem orderedDecomposition (xs : List α) (d : α → Int) (weighted inside paths : Int)
    (hid : 3 * weighted + 6 * sum xs (fun x => d x * d x) + 6 * inside = 4 * paths) :
    4 * (xs.length : Int) * paths - 6 * (sum xs d) * (sum xs d) =
      3 * (xs.length : Int) * weighted + 6 * (xs.length : Int) * inside +
        3 * sum₂ xs (fun x y => (d x - d y) * (d x - d y)) := by
  rw [sum₂, sum_sq_difference]
  have hm := congrArg (fun z : Int => (xs.length : Int) * z) hid
  try dsimp at hm
  grind

/-- An integral consequence of Cauchy--Schwarz and the counting identity. -/
theorem orderedLocalBound (xs : List α) (d : α → Int) (weighted inside paths : Int)
    (hid : 3 * weighted + 6 * sum xs (fun x => d x * d x) + 6 * inside = 4 * paths)
    (hA : 0 ≤ weighted) (hu : 0 ≤ inside) :
    3 * (sum xs d) * (sum xs d) ≤ 2 * (xs.length : Int) * paths := by
  have hC := sum_cauchy xs d
  have hD : 3 * sum xs (fun x => d x * d x) ≤ 2 * paths := by omega
  have hN : 0 ≤ (xs.length : Int) := by omega
  have hM := Int.mul_le_mul_of_nonneg_left hD hN
  grind

/-- Equality in the finite bound annihilates the total weighted change and
all internal disagreements, and makes every ordered degree difference zero. -/
theorem orderedEquality (xs : List α) (hn : 0 < xs.length) (d : α → Int)
    (weighted inside paths : Int)
    (hid : 3 * weighted + 6 * sum xs (fun x => d x * d x) + 6 * inside = 4 * paths)
    (hA : 0 ≤ weighted) (hu : 0 ≤ inside)
    (heq : 3 * sum xs d * sum xs d = 2 * (xs.length : Int) * paths) :
    weighted = 0 ∧ inside = 0 ∧ ∀ x ∈ xs, ∀ y ∈ xs, d x = d y := by
  let diff := fun x y => (d x - d y) * (d x - d y)
  have hdiff : ∀ x y, 0 ≤ diff x y := by
    intro x y
    dsimp [diff]
    by_cases h : 0 ≤ d x - d y
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hrow : ∀ x, 0 ≤ sum xs (diff x) := fun x => sum_nonneg xs (fun y _ => hdiff x y)
  have htot : 0 ≤ sum₂ xs diff := sum_nonneg xs (fun x _ => hrow x)
  have hdec := orderedDecomposition xs d weighted inside paths hid
  change _ = _ + 3 * sum₂ xs diff at hdec
  have hN : 0 < (xs.length : Int) := by omega
  have hz : (xs.length : Int) * weighted = 0 ∧ (xs.length : Int) * inside = 0 ∧ sum₂ xs diff = 0 := by
    have h₁ := Int.mul_nonneg (Int.le_of_lt hN) hA
    have h₂ := Int.mul_nonneg (Int.le_of_lt hN) hu
    simp only [Int.mul_assoc] at heq hdec
    omega
  refine ⟨(Int.mul_eq_zero.mp hz.1).resolve_left (by omega),
    (Int.mul_eq_zero.mp hz.2.1).resolve_left (by omega), ?_⟩
  intro x hx y hy
  have hx' := le_sum_of_mem xs (f := fun a => sum xs (diff a)) (fun a _ => hrow a) hx
  have hy' := le_sum_of_mem xs (f := diff x) (fun b _ => hdiff x b) hy
  change sum xs (diff x) ≤ sum₂ xs diff at hx'
  change diff x y ≤ sum xs (diff x) at hy'
  have hzero := hz.2.2
  have hxy : diff x y = 0 := by have := hdiff x y; omega
  rcases Int.mul_eq_zero.mp hxy with h | h <;> omega

end Clustered
