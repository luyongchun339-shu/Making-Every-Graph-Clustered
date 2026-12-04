import ClusterAnalysis.DensitySampling
import ClusterAnalysis.RigiditySequence
import Graphon.SamplingLemma

open MeasureTheory Set Filter Topology
open scoped unitInterval
noncomputable section
namespace ClusterAnalysis

/-- A graph on every vertex count, with cut convergence to the prescribed graphon. -/
theorem graphon_realized_by_graphs (W : GraphonI) :
    ∃ G : (n : ℕ) → Clustered.Graph n,
      Tendsto (fun n => Graphon.cutDistance (stepSequence G n) W) atTop (𝓝 0) := by
  obtain ⟨H,h⟩ := Graphon.exists_tendsto_cutDistance_ofSimpleGraphOn W
  let G : (n : ℕ) → Clustered.Graph n
    | 0 => asFiniteGraph ⊥
    | n+1 => asFiniteGraph (H n)
  refine ⟨G,(tendsto_add_atTop_iff_nat 1).mp ?_⟩
  refine squeeze_zero (g := fun n => Graphon.cutDistance W (Graphon.ofSimpleGraphOn (H n)))
    (fun _ => Graphon.cutDistance_nonneg ..) (fun n => ?_) h
  rw [stepSequence_pos,Graphon.cutDistance_symm]
  have ht := Graphon.cutDistance_triangle W (Graphon.ofSimpleGraphOn (H n)) (graphStep (asFiniteGraph (H n)))
  simpa only [sampled_graph_cut_zero,add_zero] using ht

/-- Attainability in the definition of the extremal function requires a graph on
every sufficiently large vertex count. The initial finitely many graphs are arbitrary. -/
def AttainableDensities (δ p : ℝ) : Prop :=
  ∃ G : (n : ℕ) → Clustered.Graph n,
    Tendsto (editDensity G) atTop (𝓝 δ) ∧ Tendsto (pathDensity G) atTop (𝓝 p)

/-- Graphs and genuine graphons realize exactly the same density pairs. -/
theorem attainable_iff_graphon (δ p : ℝ) :
    AttainableDensities δ p ↔ ∃ W : GraphonI, graphonTau W = δ ∧ graphonQ W = p := by
  constructor
  · rintro ⟨G,hτ,hq⟩
    obtain ⟨W,u,hu,h⟩ := graphon_cut_subsequence (stepSequence G)
    have hv := cut_convergence_densities h
    exact ⟨W,tendsto_nhds_unique hv.1 ((step_tau_limit G hτ).comp hu.tendsto_atTop),
      tendsto_nhds_unique hv.2 ((step_q_limit G hq).comp hu.tendsto_atTop)⟩
  · rintro ⟨W,rfl,rfl⟩
    obtain ⟨G,hG⟩ := graphon_realized_by_graphs W
    have h := cut_convergence_densities hG
    exact ⟨G,finite_tau_limit G h.1,finite_q_limit G h.2⟩

end ClusterAnalysis
