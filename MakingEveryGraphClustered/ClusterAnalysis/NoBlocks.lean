import ClusterAnalysis.NoBlockReduction
import ClusterAnalysis.CliqueElimination

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- At positive equality every graphon has optimal dust and constant degree.
An optimal fractional partition is purified, reduced to clique fibers, and
then the neutral split and join operations eliminate all those fibers. -/
theorem graphon_no_blocks [MeasurableSpace.CountablyGenerated α] (W : α × α → ℝ)
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1) (hs : ∀ x y, W (x,y)=W (y,x))
    (he : q μ W = (tau μ W)^2) (ht : 0 < tau μ W) :
    tau μ W = (∫ p,W p ∂μ.prod μ)/2 ∧ ∀ᵐ x ∂μ, degree μ W x = 2*tau μ W := by
  let ν := μ.prod (volume : Measure I)
  let π : α × I → α := Prod.fst
  let U := W ∘ Prod.map π π
  have hπ : MeasurePreserving π ν μ := measurePreserving_fst
  have hU : Measurable U := hm.comp (hπ.measurable.prodMap hπ.measurable)
  have hB (p) : U p ∈ Icc (0:ℝ) 1 := hw _
  have hS (x y) : U (x,y) = U (y,x) := hs _ _
  have hτ : tau ν U = tau μ W := tau_pullback hπ W hm
  have hq : q ν U = (tau ν U)^2 := by rw [hτ,←he]; exact q_pullback hπ W hm
  obtain ⟨f,hf⟩ := exists_optimal μ W hm (.of_forall hw)
  have hopt : cost ν U (hardPart ν (liftedLabel f) (measurable_liftedLabel f)) = tau ν U := by
    rw [purified_hardPart,cost_purified W hm f,hτ,hf]
  obtain ⟨b,hb,ho,hc⟩ := exists_optimal_cliqueFibers U hU hB hS _ _ hopt hq
  obtain ⟨hcost,hreg⟩ := no_blocks_of_cliques U hU hB hS b hb hc ho hq (hτ ▸ ht)
  have hj : ∫ p,U p ∂ν.prod ν = ∫ p,W p ∂μ.prod μ := by
    have hpair := hπ.prod hπ
    conv_rhs => rw [←hpair.map_eq]
    exact (integral_map hpair.measurable.aemeasurable hm.aestronglyMeasurable).symm
  rw [hτ,hj] at hcost
  refine ⟨hcost,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hreg] with x hx
  obtain ⟨t,htx⟩ := hx.exists
  rw [←hτ,← htx]
  unfold degree
  conv_lhs => rw [←hπ.map_eq]
  exact integral_map hπ.measurable.aemeasurable (hm.comp measurable_prodMk_left).aestronglyMeasurable

end ClusterAnalysis
