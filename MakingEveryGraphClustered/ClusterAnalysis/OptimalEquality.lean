import ClusterAnalysis.PurifyDegrees
import ClusterAnalysis.MoveEquality
import ClusterAnalysis.Existence

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

private theorem lifted_optimal (W : α × α → ℝ) (hm : Measurable W) (f : FractionalPartition α μ)
    (ho : cost μ W f = tau μ W) :
    cost (μ.prod (volume : Measure I)) (W ∘ Prod.map Prod.fst Prod.fst)
        (hardPart (μ.prod (volume : Measure I)) (liftedLabel f) (measurable_liftedLabel f)) =
      tau (μ.prod (volume : Measure I)) (W ∘ Prod.map Prod.fst Prod.fst) := by
  rw [purified_hardPart,cost_purified W hm f,ho,
    tau_pullback (measurePreserving_fst (μ := μ) (ν := (volume : Measure I))) W hm]

theorem optimal_fractional_errors (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
    (hs : ∀ x y, W (x,y)=W (y,x)) (f : FractionalPartition α μ)
    (ho : cost μ W f = tau μ W) (he : q μ W = (tau μ W)^2) (i : Option ℕ) :
    ∀ᵐ x ∂μ, 0 < labelMass f i x → fracError μ W f i x = 2*tau μ W := by
  let hπ := measurePreserving_fst (μ := μ) (ν := (volume : Measure I))
  have ht := tau_pullback hπ W hm
  have hq := q_pullback hπ W hm
  apply lifted_degree_transfer W hm hw f _ _ i
  have h := hard_optimal_equality (W ∘ Prod.map Prod.fst Prod.fst)
    (hm.comp (measurable_fst.prodMap measurable_fst)) (fun p => hw _)
    (liftedLabel f) (measurable_liftedLabel f) (fun x y => hs x.1 y.1)
    (lifted_optimal W hm f ho) (by rw [ht,hq,he])
  simpa only [ht] using h.1

theorem graphon_edit_bound [MeasurableSpace.CountablyGenerated α] (W : α × α → ℝ)
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1) (hs : ∀ x y, W (x,y)=W (y,x)) :
    (tau μ W)^2 ≤ q μ W := by
  obtain ⟨f,ho⟩ := exists_optimal μ W hm (.of_forall hw)
  let hπ := measurePreserving_fst (μ := μ) (ν := (volume : Measure I))
  have h := hard_optimal_bound (W ∘ Prod.map Prod.fst Prod.fst)
    (hm.comp (measurable_fst.prodMap measurable_fst)) (fun p => hw _)
    (liftedLabel f) (measurable_liftedLabel f) (fun x y => hs x.1 y.1)
    (lifted_optimal W hm f ho)
  simpa only [tau_pullback hπ W hm,q_pullback hπ W hm] using h

end ClusterAnalysis
