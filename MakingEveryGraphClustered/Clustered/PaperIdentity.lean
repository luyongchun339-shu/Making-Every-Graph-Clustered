import Clustered.Global

/-! The counting identity and variance decomposition, with exactly the
ordinary unordered counts of the manuscript. We clear the denominator n in
the variance so that all formulas are equalities of integers, even at n=0. -/
namespace Clustered

def Graph.degreeError (G : Graph n) (b : Partition n) (v : Fin n) : Int :=
  sum (List.finRange n) (pairError G.edge b v)

def Graph.internalErrors (G : Graph n) (b : Partition n) : Int :=
  pairs (List.finRange n) (insideError G.edge b)

def Graph.delta (G : Graph n) (b : Partition n) (op : Op) (v : Fin n) : Int :=
  (G.cost (move G.edge b op v) : Int) - (G.cost b : Int)

def Graph.weightedDelta (G : Graph n) (b : Partition n) (v : Fin n) : Int :=
  G.delta b .newBlock v + G.delta b .join v + G.delta b .split v + 2 * G.delta b .single v

def Graph.gap (G : Graph n) (b : Partition n) : Int :=
  (n : Int) * (G.paths : Int) - (G.cost b : Int)^2

theorem Graph.degree_sum (G : Graph n) (b : Partition n) :
    sum (List.finRange n) (G.degreeError b) = 2 * (G.cost b : Int) := G.ordered_cost b

theorem Graph.internal_nonneg (G : Graph n) (b : Partition n) : 0 ≤ G.internalErrors b :=
  pairs_nonneg _ _ (insideError_nonneg _ _)

theorem Graph.weightedDelta_nonneg (G : Graph n) (b : Partition n) (hl : G.LocalOptimal b)
    (v : Fin n) : 0 ≤ G.weightedDelta b v := by
  have hh (op : Op) : 0 ≤ G.delta b op v := by
    have := hl v op
    unfold Graph.delta
    omega
  have := hh .newBlock
  have := hh .join
  have := hh .split
  have := hh .single
  unfold Graph.weightedDelta
  omega

/-- Lemma 2.1 in the manuscript. -/
theorem Graph.counting_identity (G : Graph n) (b : Partition n) :
    sum (List.finRange n) (G.weightedDelta b) =
      4 * (G.paths : Int) - sum (List.finRange n) (fun x => G.degreeError b x ^ 2) -
      2 * G.internalErrors b := by
  let X := List.finRange n
  have hW (v : Fin n) : sum₂ X (weightedChange G.edge b v) = 2 * G.weightedDelta b v := by
    rw [sum₂_weightedChange]
    simp only [X, G.sum₂_pairChange, Graph.weightedDelta, Graph.delta]
    omega
  have hs (x y : Fin n) : insideError G.edge b x y = insideError G.edge b y x := by
    by_cases h : b x = b y
    · simp [insideError, h, pairError_symm _ _ G.symm x y]
    · simp [insideError, h, Ne.symm h]
  have hI : sum₂ X (insideError G.edge b) = 2 * G.internalErrors b :=
    ordered_two X _ hs (fun x => by simp [insideError])
  have hP : sum₃ X (p3 G.edge) = 6 * (G.paths : Int) := G.ordered_paths
  have H := globalAccounting X (vertices_nodup n) G.edge b G.symm G.loopless
  rw [hP, hI] at H
  change 3 * sum X (fun v => sum₂ X (weightedChange G.edge b v)) +
        6 * sum X (fun x => G.degreeError b x * G.degreeError b x) +
        6 * (2 * G.internalErrors b) = 4 * (6 * (G.paths : Int)) at H
  simp only [hW, sum_mul_left] at H
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  change sum X (G.weightedDelta b) = 4 * (G.paths : Int) -
      sum X (fun x => G.degreeError b x * G.degreeError b x) - 2*G.internalErrors b
  omega

/-- The scaled form of the degree variance. -/
theorem Graph.degree_variance (G : Graph n) (b : Partition n) :
    sum (List.finRange n) (fun x => ((n : Int)*G.degreeError b x - 2*(G.cost b : Int))^2) =
      (n : Int)^2 * sum (List.finRange n) (fun x => G.degreeError b x ^ 2) -
      4 * (n : Int) * (G.cost b : Int)^2 := by
  let X := List.finRange n
  let N : Int := n
  let C : Int := G.cost b
  have hm : sum X (G.degreeError b) = 2*C := G.degree_sum b
  have hn : (X.length : Int) = N := by simp [X, N]
  calc
    _ = sum X (fun x => N^2 * G.degreeError b x ^ 2 - (4*N*C) * G.degreeError b x + 4*C^2) := by
      apply sum_congr
      intro x _
      change (N*G.degreeError b x - 2*C)^2 = _
      grind
    _ = _ := by
      simp only [sum_add, sum_sub, sum_mul_left, sum_const, hn, hm]
      change N^2 * _ - 4*N*C*(2*C) + 4*(N*C^2) = N^2 * _ - 4*N*C^2
      grind

/-- Lemma 3.1 after multiplying by 4n. In particular the internal-error
contribution has a positive sign when added to the total change of cost. -/
theorem Graph.decomposition (G : Graph n) (b : Partition n) :
    4 * (n : Int) * G.gap b =
      (n : Int)^2 * (sum (List.finRange n) (G.weightedDelta b) + 2*G.internalErrors b) +
      sum (List.finRange n) (fun x => ((n : Int)*G.degreeError b x - 2*(G.cost b : Int))^2) := by
  rw [G.degree_variance, G.counting_identity]
  unfold Graph.gap
  grind

end Clustered
