import ClusterAnalysis.StepLimits
import ClusterAnalysis.RigidityAlignment
import Graphon.SamplingICL
open MeasureTheory Set Filter Topology
open scoped unitInterval
noncomputable section
namespace ClusterAnalysis

open Classical in
def asFiniteGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Clustered.Graph n where
  edge i j := decide (G.Adj i j)
  symm i j := by simp [G.adj_comm i j]
  loopless i := by simp

/-- The graph obtained by sampling, embedded on an arbitrary equal partition,
has zero cut distance from the usual equal-interval adjacency graphon. -/
theorem sampled_graph_cut_zero {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) :
    Graphon.cutDistance (Graphon.ofSimpleGraphOn G : GraphonI) (graphStep (asFiniteGraph G))=0 := by
  classical
  let S := fun i : Fin n => canonicalLabel n ⁻¹' {i}
  let T := Graphon.equipartitionCell (α := I) (μ := volume) n
  let P := labelPartition (μ := volume) (canonicalLabel n) (measurable_canonicalLabel n)
  let Q := Graphon.equipartition (α := I) (μ := volume) n
  have hs (i : Fin n) : S i ∈ P.parts := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have ht (i : Fin n) : T i ∈ Q.parts := Graphon.equipartitionCell_mem n i
  have heq (i : Fin n) : volume (S i) = volume (T i) :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      ((canonicalLabel_mass n i).trans (by simpa only [one_div] using (Graphon.equipartitionCell_measure (α:=I) (μ:=volume) n i).symm))
  obtain ⟨e,he,ha⟩ := Graphon.MeasurePreserving.exists_controlled_cell_alignment P Q S T hs ht
    (fibers_injective (NeZero.pos n) _ (canonicalLabel_mass n)) (Graphon.equipartitionCell_injective n) heq
  have halign : ∀ᵐ x ∂(volume : Measure I), e x ∈ T (canonicalLabel n x) := by
    filter_upwards [ae_all_iff.mpr ha] with x hx using hx _ rfl
  let coeff := fun A B : Set I =>
    if h : (∃ i, T i=A) ∧ (∃ i, T i=B) then (if G.Adj h.1.choose h.2.choose then (1:ℝ) else 0) else 0
  have coeffCell (i j : Fin n) : coeff (T i) (T j) = adjacency (asFiniteGraph G) (i,j) := by
    have h : (∃ i', T i'=T i) ∧ (∃ j', T j'=T j) := ⟨⟨i,rfl⟩,j,rfl⟩
    dsimp only [coeff]
    rw [dif_pos h]
    have hinj : Function.Injective T := Graphon.equipartitionCell_injective n
    rw [hinj h.1.choose_spec,hinj h.2.choose_spec]
    simp [asFiniteGraph,adjacency]
  let U := (Graphon.ofSimpleGraphOn G : GraphonI)
  have huv : U.toAEEqFun =ᵐ[volume.prod volume] Graphon.mkStepFun Q coeff :=
    AEEqFun.coeFn_mk _ _
  have hp : graphStep (asFiniteGraph G) = Graphon.pullback U e he := by
    apply Graphon.ext
    apply SymmKernel.ext
    apply AEEqFun.ext
    filter_upwards [graphStep_ae (asFiniteGraph G),Graphon.pullback_ae U e he,(he.prod he).quasiMeasurePreserving.ae huv,
      Measure.quasiMeasurePreserving_fst.ae halign,Measure.quasiMeasurePreserving_snd.ae halign] with p h₁ h₂ h₃ hx hy
    change U.toAEEqFun (e p.1,e p.2) = Graphon.mkStepFun Q coeff (e p.1,e p.2) at h₃
    rw [h₁,h₂,h₃]
    exact ((Graphon.mkStepFun_eq_at Q coeff (ht _) (ht _) ⟨hx,hy⟩).trans (coeffCell _ _)).symm
  change Graphon.cutDistance U _=0
  rw [hp]
  exact Graphon.cutDistance_pullback_eq_zero U e he

end ClusterAnalysis
