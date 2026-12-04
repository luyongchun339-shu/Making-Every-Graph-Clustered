import Clustered.Cut

namespace Clustered.Cut

def center (edge : V → V → Bool) (x y z : V) : Int :=
  bit (edge x y) * bit (edge x z) * bit (!(edge y z))

private theorem center_point (G : Graph n) (x y z : Fin n) :
    center G.edge x y z + center G.edge y z x + center G.edge z x y =
      p3 G.edge x y z +
      ((if y = z then bit (G.edge x y) else 0) + (if z = x then bit (G.edge y z) else 0) +
        (if x = y then bit (G.edge z x) else 0)) := by
  have hs₁ := G.symm y x
  have hs₂ := G.symm z y
  have hs₃ := G.symm z x
  by_cases h : x = y
  · subst y
    by_cases h : x = z
    · subst z; simp [center, G.loopless]
    · cases e : G.edge x z <;> simp_all [center, G.loopless, Ne.symm]
  by_cases h' : y = z
  · subst z
    cases e : G.edge x y <;> simp_all [center, G.loopless, Ne.symm]
  by_cases h'' : z = x
  · subst z
    cases e : G.edge x y <;> simp_all [center, G.loopless, Ne.symm]
  cases e₁ : G.edge x y <;> cases e₂ : G.edge y z <;> cases e₃ : G.edge x z <;>
    simp_all [center, p3, Ne.symm]

private theorem sum₃_cycle (xs : List α) (f : α → α → α → Int) :
    sum₃ xs (fun x y z => f x y z + f y z x + f z x y) = 3 * sum₃ xs f := by
  rw [sum₃_lin]
  have := sum₃_rotate xs f
  have := sum₃_rotate xs (fun x y z => f y z x)
  omega

theorem pathSum_graph (G : Graph n) :
    pathSum (List.finRange n) (graphLayers G) = 16 * (G.paths : Int) +
      8 * sum₂ (List.finRange n) (fun x y => bit (G.edge x y)) := by
  let xs := List.finRange n
  let diag := fun x y z => if y = z then bit (G.edge x y) else 0
  have h : sum₃ xs (fun x y z => center G.edge x y z + center G.edge y z x + center G.edge z x y) =
      sum₃ xs (fun x y z => p3 G.edge x y z + (diag x y z + diag y z x + diag z x y)) :=
    sum₃_congr xs (fun x _ y _ z _ => center_point G x y z)
  have hadd (f g : Fin n → Fin n → Fin n → Int) : sum₃ xs (fun x y z => f x y z + g x y z) =
      sum₃ xs f + sum₃ xs g := by simp [sum₃, sum₂, sum_add]
  rw [sum₃_cycle, hadd, sum₃_cycle] at h
  have hd := sum₃_diagonal xs (vertices_nodup n) (fun x y => bit (G.edge x y))
  change sum₃ xs diag = _ at hd
  rw [hd] at h
  have hp : sum₃ xs (p3 G.edge) = 6 * (G.paths : Int) := G.ordered_paths
  rw [hp] at h
  have hc : pathSum xs (graphLayers G) = 8 * sum₃ xs (center G.edge) := by
    simp only [pathSum, sum₃, sum₂, ← sum_mul_left]
    apply sum_congr
    intro x _
    apply sum_congr
    intro y _
    apply sum_congr
    intro z _
    simp only [Layers.compl_val, graph_val, center]
    cases G.edge x y <;> cases G.edge x z <;> cases G.edge y z <;> decide
  change pathSum xs (graphLayers G) = _
  rw [hc]
  change _ = _ + 8 * sum₂ xs _ 
  omega

def size [DecidableEq β] (xs : List α) (b : α → β) (i : β) : Int :=
  sum xs (fun t => bit (decide (b t = i)))

theorem model_pairs [DecidableEq β] (xs : List α) (b : α → β) :
    sum₂ xs (cell b) = sum xs (fun x => size xs b (b x)) := by
  apply sum_congr
  intro x _
  apply sum_congr
  intro y _
  simp [cell, eq_comm]

theorem model_paths [DecidableEq β] (xs : List α) (b : α → β) :
    pathSum xs (modelLayers b) = sum xs (fun x => size xs b (b x) * size xs b (b x)) := by
  calc
    _ = sum₃ xs (fun x y z => bit (decide (b y = b x)) * bit (decide (b z = b x))) := by
      apply sum₃_congr
      intro x _ y _ z _
      simp only [Layers.compl_val, model_val, cell]
      by_cases hy : b y = b x <;> by_cases hz : b z = b x <;>
        simp_all [eq_comm, bit]
    _ = _ := by simp only [sum₃, sum₂, sum_mul_left, sum_mul_right, size]

theorem orderedEdges_bounds (G : Graph n) :
    0 ≤ sum₂ (List.finRange n) (fun x y => bit (G.edge x y)) ∧
      sum₂ (List.finRange n) (fun x y => bit (G.edge x y)) ≤ (n : Int)*n := by
  constructor
  · exact sum_nonneg _ (fun x _ => sum_nonneg _ (fun y _ => by cases h : G.edge x y <;> simp [h,bit]))
  · have h := sum₂_bounds (List.finRange n) (fun x y => bit (G.edge x y)) 1
      (fun x y => by cases h : G.edge x y <;> simp [h,bit])
    simpa using h.2

theorem paths_cut (G : Graph n) [DecidableEq β] (b : Fin n → β) (e : Int)
    (hc : Close (List.finRange n) (fun x y => 2 * bit (G.edge x y) - cell b x y) e) :
    -(12*(n : Int)*e + 8*(n : Int)*n) ≤
        16 * (G.paths : Int) - sum (List.finRange n)
          (fun x => size (List.finRange n) b (b x) * size (List.finRange n) b (b x)) ∧
      16 * (G.paths : Int) - sum (List.finRange n)
          (fun x => size (List.finRange n) b (b x) * size (List.finRange n) b (b x)) ≤ 12*(n : Int)*e := by
  have hc' : Close (List.finRange n) (fun x y => (graphLayers G).val x y - (modelLayers b).val x y) e := by
    simpa only [model_val, graph_val] using hc
  have hh := path_cut (List.finRange n) (graphLayers G) (modelLayers b) e hc'
  rw [pathSum_graph G, model_paths, List.length_finRange] at hh
  have hed := orderedEdges_bounds G
  simp only [Int.mul_assoc] at *
  omega

end Clustered.Cut
