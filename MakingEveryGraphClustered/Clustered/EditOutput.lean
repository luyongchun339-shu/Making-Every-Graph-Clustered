import Clustered.RandomBinomial

/-! Extracting a list of unordered edge modifications from the returned
partition. The list is duplicate-free and applying its toggles constructs
the certified disjoint union of cliques. -/
namespace Clustered
open RandomGraph

def Graph.editEdges (G : Graph n) (b : Partition n) : List (Fin n × Fin n) :=
  (RandomGraph.edges n).filter (fun xy => G.edge xy.1 xy.2 != target b xy)

/-- Toggle the set of unordered edges represented by increasing pairs. -/
def Graph.applyEdits (G : Graph n) (es : List (Fin n × Fin n)) : Graph n where
  edge x y := if x=y then false else if key x y ∈ es then !(G.edge x y) else G.edge x y
  loopless x := by simp
  symm x y := by simp only [eq_comm (a:=x) (b:=y),key_symm (x:=x) (y:=y),G.symm x y]

private theorem edgeKey (G : Graph n) (x y : Fin n) :
    G.edge (key x y).1 (key x y).2 = G.edge x y := by
  by_cases h : x<y <;> simp [key,h,G.symm y x]

private theorem targetKey (b : Partition n) (x y : Fin n) :
    target b (key x y) = decide (b x = b y) := by
  by_cases h : x<y <;> simp [target,key,h,eq_comm]

theorem Graph.applyEditEdges_correct (G : Graph n) (b : Partition n) (x y : Fin n) (hne : x≠y) :
    (G.applyEdits (G.editEdges b)).edge x y = decide (b x=b y) := by
  have hmem : key x y ∈ G.editEdges b ↔ G.edge x y ≠ decide (b x=b y) := by
    simp [Graph.editEdges,List.mem_filter,key_mem hne,edgeKey,targetKey]
  simp only [Graph.applyEdits,hne,↓reduceIte,hmem]
  cases G.edge x y <;> cases decide (b x=b y) <;> decide

theorem Graph.editEdges_length (G : Graph n) (b : Partition n) : (G.editEdges b).length = G.cost b := by
  let f := fun xy : Key n => G.edge xy.1 xy.2
  have he : graph f = G := by
    have ext (X Y : Graph n) (h : X.edge = Y.edge) : X=Y := by
      cases X; cases Y; cases h; rfl
    apply ext
    funext x y
    change (if x=y then false else G.edge (key x y).1 (key x y).2) = G.edge x y
    by_cases hh : x=y
    · subst y; simp [G.loopless]
    · simp only [hh,↓reduceIte]
      exact edgeKey G x y
  have length_misses (xs : List (Key n)) :
      (xs.filter fun p => f p != target b p).length = misses xs f (target b) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases ha : f x <;> cases hb : target b x <;> simp [List.filter,misses,ha,hb,ih,Nat.add_comm]
  exact (length_misses (RandomGraph.edges n)).trans ((cost_misses b f).symm.trans (congrArg (fun H : Graph n => H.cost b) he))

def Graph.solveEdits (G : Graph n) := G.editEdges (fun x => G.solve.state[x])

/-- The actual edits form a list of strictly increasing, distinct unordered
pairs, give a cluster graph and satisfy the sharp edit bound. -/
theorem Graph.solveEdits_spec (G : Graph n) :
    G.solveEdits.Nodup ∧ (∀ p ∈ G.solveEdits, p.1<p.2) ∧
      (G.applyEdits G.solveEdits).IsCluster ∧ G.solveEdits.length^2 ≤ n*G.paths := by
  let b := fun x : Fin n => G.solve.state[x]
  have nodup : (RandomGraph.edges n).Nodup := keys_nodup _ (vertices_nodup n)
  refine ⟨nodup.filter _,fun p hp => keys_ordered (sorted_vertices n) (List.mem_filter.mp hp).1,
    ⟨b,fun x y hxy => G.applyEditEdges_correct b x y hxy⟩,?_⟩
  change (G.editEdges b).length^2 ≤ _
  rw [G.editEdges_length]
  exact G.solve_bound

end Clustered
