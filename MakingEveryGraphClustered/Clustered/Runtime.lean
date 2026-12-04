import Clustered.Algorithm

/-! Combinatorial complexity bounds for the implemented scans. A vertex probe
reads or compares a bounded number of adjacency entries or block labels. This
is the paper's random-access adjacency-matrix model. `workBudget` charges
upper bounds for the scans rather than Lean interpreter instructions. -/
namespace Clustered

/-- Number of summands visited by the recursion on unordered pairs. -/
def pairVisits (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | _ :: tail => tail.length + pairVisits tail

theorem pairVisits_formula (xs : List α) :
    2 * pairVisits xs + xs.length = xs.length ^ 2 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [pairVisits, List.length_cons]
    grind

theorem pairs_le_visits (xs : List α) (f : α → α → Int) (h : ∀ x y, f x y ≤ 1) :
    pairs xs f ≤ (pairVisits xs : Int) := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a xs ih =>
    have hz := sum_nonneg xs (f := fun y => 1 - f a y)
      (fun y _ => Int.sub_nonneg_of_le (h a y))
    rw [sum_sub, sum_const] at hz
    simp only [pairs, pairVisits, Int.natCast_add]
    omega

theorem Graph.edges_le_visits (G : Graph n) : G.edges ≤ pairVisits (List.finRange n) := by
  have he := pairs_le_visits (List.finRange n)
    (fun x y => if G.edge x y then 1 else 0) (fun x y => by split <;> decide)
  unfold Graph.edges
  omega

theorem Graph.solve_updates (G : Graph n) : G.solve.updates ≤ G.edges := by
  have := G.solve_spec.2.1
  omega

theorem Graph.solve_inspections (G : Graph n) (hn : 0 < n) :
    G.solve.inspected ≤ 8*n^3 := by
  have hu := G.solve_updates
  have he := G.edges_le_visits
  have hp := pairVisits_formula (List.finRange n)
  simp only [List.length_finRange] at hp
  have hc := G.solve_spec.2.2
  have h : G.solve.updates + 1 ≤ n*n + 1 := by grind
  have hmul := Nat.mul_le_mul_right (4*n) h
  have h₁ : 1 ≤ n*n := Nat.mul_pos hn hn
  have h₂ := Nat.mul_le_mul_right n h₁
  grind

/-- A scan allowance in constant-time matrix/word operations. It charges a
candidate for construction of its raw labels, at most `n²` comparisons to
compress the labels, and one scan of unordered pairs to evaluate its cost.
A round also evaluates the current cost. Two extra charges allow for setup. -/
def workBudget (n inspections updates : Nat) : Nat :=
  (inspections + updates + 2) * (6*n^2 + 8*n + 4)

theorem Graph.solve_workBudget (G : Graph n) (hn : 0 < n) :
    workBudget n G.solve.inspected G.solve.updates ≤ 198*n^5 := by
  have hc := G.solve_inspections hn
  have he := G.edges_le_visits
  have hu := G.solve_updates
  have hp := pairVisits_formula (List.finRange n)
  simp only [List.length_finRange] at hp
  have h₁ : 1 ≤ n^2 := Nat.pow_pos hn
  have h₂ : n ≤ n^2 := by have := Nat.mul_le_mul_right n hn; grind
  have h₃ : n^2 ≤ n^3 := by have := Nat.mul_le_mul_right (n^2) hn; grind
  have ha : G.solve.inspected + G.solve.updates + 2 ≤ 11*n^3 := by omega
  have hb : 6*n^2 + 8*n + 4 ≤ 18*n^2 := by omega
  have hh := Nat.mul_le_mul ha hb
  unfold workBudget
  grind

end Clustered
