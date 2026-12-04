import Clustered.Global
import Clustered.RigidityLocal

/-! Rigidity in the finite inequality. A neutral split of clique blocks
shows that an external vertex has the same adjacency to every vertex in
any one block. Comparing the join and new-block moves then rules out
every edge joining different blocks. -/
namespace Clustered

private theorem term_zero (xs : List α) (f : α → α → Int)
    (hn : ∀ a ∈ xs, ∀ b ∈ xs, 0 ≤ f a b) (hz : sum₂ xs f = 0)
    (a : α) (ha : a ∈ xs) (b : α) (hb : b ∈ xs) : f a b = 0 := by
  have hr := le_sum_of_mem xs (f := fun x => sum xs (f x))
    (fun x hx => sum_nonneg xs (hn x hx)) ha
  have hc := le_sum_of_mem xs (hn a ha) hb
  have h := hn a ha b hb
  unfold sum₂ at hz
  change sum xs (f a) ≤ sum xs (fun x => sum xs (f x)) at hr
  omega

/-- Equality data obtained from the counting identity determine the graph
and the partition, even without using the equal-degree part of equality. -/
theorem Graph.cluster_of_neutral (G : Graph n) (b : Partition n)
    (hin : ∀ x y, insideError G.edge b x y = 0)
    (neutral : ∀ v op, sum₂ (List.finRange n) (pairChange G.edge b op v) = 0) :
    ∀ x y, x ≠ y → G.edge x y = decide (b x = b y) := by
  have hsplit (v a c : Fin n) : pairChange G.edge b .split v a c = 0 :=
    term_zero _ _ (fun x _ y _ => split_nonneg hin v x y) (neutral v .split) a (mem_vertices a) c (mem_vertices c)
  have hmerge (v a c : Fin n) : pairChange G.edge b .join v a c ≤ pairChange G.edge b .newBlock v a c :=
    join_le_new G.symm v a c (external_complete G.symm hin hsplit v)
  intro x y hxy
  by_cases hB : b x = b y
  · simpa [hB] using within_edge hin hxy hB
  · have h : sum₂ (List.finRange n) (fun a c => pairChange G.edge b .newBlock x a c -
          pairChange G.edge b .join x a c) = 0 := by
      simp only [sum₂, sum_sub]
      have h₁ := neutral x .newBlock
      have h₂ := neutral x .join
      unfold sum₂ at h₁ h₂
      omega
    have hp := term_zero _ _ (fun a _ c _ => Int.sub_nonneg_of_le (hmerge x a c))
      h x (mem_vertices x) y (mem_vertices y)
    have hB' : b y ≠ b x := Ne.symm hB
    cases he : G.edge x y
    · simp [hB]
    · have hlt := join_lt_new_incident (edge := G.edge) x y hB' he
      omega

/-- Exact finite equality in Theorem 1.1, including the empty graph. -/
theorem Graph.equality_iff (G : Graph n) : G.tau ^ 2 = n * G.paths ↔ G.IsCluster := by
  constructor
  · intro he
    by_cases hn : 0 < n
    · obtain ⟨hin, neutral⟩ := G.equality_data G.optimum hn G.optimum_local he
      exact ⟨G.optimum, G.cluster_of_neutral G.optimum hin neutral⟩
    · exact ⟨G.optimum, fun x _ _ => False.elim (by have := x.isLt; omega)⟩
  · intro hc
    simp [(G.tau_zero_iff).mpr hc, Graph.IsCluster.paths_zero G hc]

end Clustered
