import Std

/-!
# Half-density block models

A finite list of distinct labels enumerates the blocks. A label of weight
`w i` has probability `w i / N`, where `N` is the sum of the integer
weights. Zero weights are permitted; the probability interpretation uses
`N > 0`. Every pair in one block is joined with probability one half,
independently of the other pairs, and cross pairs have edge probability zero.

All identities use integer numerators. This gives an exact computation of
the pair editing functional and centered induced path density for rational
block measures. No graph limit or concentration theorem is assumed here.
-/

namespace Clustered.HalfBlocks

def total (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => f x + total rest f

private theorem total_congr (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem total_zero (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [total]

private theorem total_mul (xs : List α) (c : Nat) (f : α → Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs <;> simp_all [total, Nat.mul_add]

private theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs <;> simp_all [total] <;> omega

private theorem total_mono (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem total_eq_zero_iff (xs : List α) (f : α → Nat) :
    total xs f = 0 ↔ ∀ x ∈ xs, f x = 0 := by
  induction xs <;> simp_all [total, Nat.add_eq_zero]

private theorem total_single (xs : List Nat) (h : xs.Nodup) (a : Nat) (f : Nat → Nat) :
    total xs (fun x => if x = a then f x else 0) = if a ∈ xs then f a else 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.nodup_cons.mp h
    by_cases he : x = a
    · subst x
      simp [total, ih hs, hx]
    · simp [total, ih hs, he, Ne.symm he]

/-- Twice the edge probability in the cell with labels `i,j`. -/
def twiceEdge (i j : Nat) : Nat := if i = j then 1 else 0

/-- `K i j / D` is the conditional probability of placing a sampled pair
in the same editing block; `0 ≤ K i j ≤ D`. This cost is multiplied by
`4 * D * N^2`. The input can be a cell average of a finer partition. -/
def editNumerator (B : List Nat) (w : Nat → Nat) (D : Nat) (K : Nat → Nat → Nat) : Nat :=
  total B (fun i => total B (fun j => w i * w j *
    (twiceEdge i j * (D - K i j) + (2 - twiceEdge i j) * K i j)))

/-- Induced path probability with specified center, divided by two as in
the paper's definition of `q`, and multiplied by `16 * N^3`. -/
def pathNumerator (B : List Nat) (w : Nat → Nat) : Nat :=
  total B (fun i => total B (fun j => total B (fun k => w i * w j * w k *
    (twiceEdge i j * twiceEdge i k * (2 - twiceEdge j k)))))

def moment (B : List Nat) (w : Nat → Nat) (p : Nat) : Nat :=
  total B (fun i => w i ^ p)

/-- For the partition with zero same-block probability the edit cost is
`(Σ w_i²)/(4 N²)`. -/
theorem empty_edit (B : List Nat) (hB : B.Nodup) (w : Nat → Nat) (D : Nat) :
    editNumerator B w D (fun _ _ => 0) = D * moment B w 2 := by
  unfold editNumerator moment
  rw [← total_mul]
  apply total_congr
  intro i hi
  apply Eq.trans (b := total B (fun j => if j = i then D * w j ^ 2 else 0))
  · apply total_congr
    intro j _
    by_cases h : j = i
    · subst j
      simp [twiceEdge]
      grind only
    · simp [twiceEdge, h, Ne.symm h]
  · simp [total_single B hB, hi]

/-- The zero kernel minimizes the cost even among all rational kernels
with values in `[0,1]`, hence also among those coming from partitions. -/
theorem minimum_edit (B : List Nat) (hB : B.Nodup) (w : Nat → Nat) (D : Nat)
    (K : Nat → Nat → Nat) (hK : ∀ i ∈ B, ∀ j ∈ B, K i j ≤ D) :
    D * moment B w 2 ≤ editNumerator B w D K := by
  rw [← empty_edit B hB w D]
  unfold editNumerator
  apply total_mono
  intro i hi
  apply total_mono
  intro j hj
  apply Nat.mul_le_mul_left
  by_cases h : i = j
  · subst j
    have hk := hK i hi i hi
    simp [twiceEdge]
    omega
  · simp [twiceEdge, h]

/-- All three sampled labels must agree for a centered path to occur. -/
theorem path_moment (B : List Nat) (hB : B.Nodup) (w : Nat → Nat) :
    pathNumerator B w = moment B w 3 := by
  unfold pathNumerator moment
  apply total_congr
  intro i hi
  apply Eq.trans (b := total B (fun j => if j = i then w j ^ 3 else 0))
  · apply total_congr
    intro j _
    by_cases h : j = i
    · subst j
      simp only [ite_true]
      apply Eq.trans (b := total B (fun k => if k = i then w k ^ 3 else 0))
      · apply total_congr
        intro k _
        by_cases hk : k = i
        · subst k
          simp [twiceEdge]
          grind only
        · simp [twiceEdge, hk, Ne.symm hk]
      · simp [total_single B hB, hi]
    · simp [twiceEdge, h, Ne.symm h, total_zero]
  · simp [total_single B hB, hi]

/-- A pair of block weights contributes zero exactly when one is zero or
they agree. The sum of both truncated differences equals the absolute
difference in the natural numbers. -/
def pairTerm (a b : Nat) : Nat := a * b * ((a-b) + (b-a))^2

private theorem pairTerm_identity (a b : Nat) :
    pairTerm a b + 2*a^2*b^2 = a*b^3 + a^3*b := by
  unfold pairTerm
  rcases Nat.le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have h : a - (a+d) = 0 := by omega
    rw [h, Nat.add_sub_cancel_left]
    grind only
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    have h : b - (b+d) = 0 := by omega
    rw [h, Nat.add_sub_cancel_left]
    grind only

theorem pairTerm_eq_zero_iff (a b : Nat) :
    pairTerm a b = 0 ↔ a = 0 ∨ b = 0 ∨ a = b := by
  simp only [pairTerm, Nat.mul_eq_zero, Nat.pow_eq_zero]
  omega

def pairSum (B : List Nat) (w : Nat → Nat) : Nat :=
  match B with
  | [] => 0
  | i :: is => total is (fun j => pairTerm (w i) (w j)) + pairSum is w

/-- Exact weighted Cauchy identity. The right side displays every source
of strict inequality within the half-density block family. -/
theorem moment_identity (B : List Nat) (w : Nat → Nat) :
    moment B w 1 * moment B w 3 =
      (moment B w 2)^2 + pairSum B w := by
  induction B with
  | nil => simp [moment, total, pairSum]
  | cons i is ih =>
    have h : total is (fun j => pairTerm (w i) (w j)) +
        (2*w i^2) * moment is w 2 = w i * moment is w 3 + w i^3 * moment is w 1 := by
      unfold moment
      rw [← total_mul, ← total_mul, ← total_mul, ← total_add, ← total_add]
      apply total_congr
      intro j _
      simp only [Nat.pow_one]
      exact pairTerm_identity _ _
    simp only [moment, total] at ih h ⊢
    simp only [pairSum, Nat.pow_one]
    grind only

/-- Zero-weight cells impose no restriction on the other block sizes. -/
theorem pairSum_eq_zero_iff (B : List Nat) (w : Nat → Nat) :
    pairSum B w = 0 ↔
    ∀ i ∈ B, ∀ j ∈ B, 0 < w i → 0 < w j → w i = w j := by
  induction B with
  | nil => simp [pairSum]
  | cons i is ih =>
    simp only [pairSum, Nat.add_eq_zero, total_eq_zero_iff, pairTerm_eq_zero_iff, ih]
    constructor
    · rintro ⟨ha, hb⟩ x hx y hy hpx hpy
      simp only [List.mem_cons] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · have := ha y hy
        omega
      · have := ha x hx
        omega
      · exact hb x hx y hy hpx hpy
    · intro h
      constructor
      · intro j hj
        by_cases hx : 0 < w i
        · by_cases hy : 0 < w j
          · exact Or.inr (Or.inr (h i (by simp) j (by simp [hj]) hx hy))
          · omega
        · omega
      · intro x hx y hy
        exact h x (by simp [hx]) y (by simp [hy])

/-- After clearing the denominators, `τ² = q` is exactly equality of
the positive weights for every finite rational half-density block model. -/
theorem equality_iff_equal_positive_weights (B : List Nat) (w : Nat → Nat) :
    (moment B w 2)^2 = moment B w 1 * moment B w 3 ↔
    ∀ i ∈ B, ∀ j ∈ B, 0 < w i → 0 < w j → w i = w j := by
  rw [moment_identity, ← pairSum_eq_zero_iff]
  omega

theorem block_inequality (B : List Nat) (w : Nat → Nat) :
    (moment B w 2)^2 ≤ moment B w 1 * moment B w 3 := by
  rw [moment_identity]
  omega

private theorem total_const (B : List Nat) (c : Nat) :
    total B (fun _ => c) = B.length * c := by
  induction B <;> simp_all [total, Nat.succ_mul] <;> omega

/-- With `k` equal nonempty cells, the common factor cancels in the
normalized editing and path densities. The two identities give
`τ = 1/(4k)` and `q = 1/(16 k²)` when `k,c > 0`. -/
theorem equal_block_densities (B : List Nat) (c : Nat) :
    B.length * moment B (fun _ => c) 2 = (moment B (fun _ => c) 1)^2 ∧
    B.length^2 * moment B (fun _ => c) 3 = (moment B (fun _ => c) 1)^3 := by
  simp only [moment, total_const, Nat.pow_one]
  constructor <;> grind only

end Clustered.HalfBlocks
