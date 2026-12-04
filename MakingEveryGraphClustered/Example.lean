import Clustered.EditOutput

open Clustered

/-- Path on three vertices with center 1. -/
def pathThree : Graph 3 where
  edge x y := decide ((x.val+1 = y.val) ∨ (y.val+1 = x.val))
  symm x y := by simp only [or_comm]
  loopless x := by simp

/-- Two disjoint cliques on the pairs {0,1} and {2,3}. -/
def twoCliques : Graph 4 where
  edge x y := decide (x ≠ y ∧ x.val/2 = y.val/2)
  symm x y := by simp only [ne_comm, eq_comm]
  loopless x := by simp

example : pathThree.paths = 1 := by decide
example : vectorCost pathThree pathThree.solve.state = 1 := by decide
example : twoCliques.paths = 0 := by decide
example : vectorCost twoCliques twoCliques.solve.state = 0 := by decide

def showRun (name : String) (G : Graph n) : IO Unit := do
  let r := G.solve
  IO.println s!"{name} | edges={G.edges}, P={G.paths}, labels={r.state.toArray}, cost={vectorCost G r.state}, edits={G.solveEdits}, updates={r.updates}, candidates inspected={r.inspected}"

def main : IO Unit := do
  showRun "P3" pathThree
  showRun "Two disjoint edges" twoCliques
