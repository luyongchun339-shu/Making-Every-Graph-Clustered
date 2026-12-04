import ClusterAnalysis.Minimizing
import ClusterAnalysis.Optimal

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ClusterAnalysis

/-- Lemma (existence) of the manuscript. The minimizing sequence and its
ordering are constructed inside this theorem. Countable generation suffices
for separability, and no assumption of atomlessness is needed here. -/
theorem exists_optimal {α : Type*} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]
    (μ : Measure α) [IsProbabilityMeasure μ] (W : α × α → ℝ)
    (hm : Measurable W) (hw : ∀ᵐ p ∂μ.prod μ, W p ∈ Icc (0:ℝ) 1) :
    ∃ f : FractionalPartition α μ, cost μ W f = tau μ W := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨F,hlim,hb⟩ := exists_ranked_minimizing_sequence W hw
  apply exists_optimal_of_sorted W hm hw F _ hlim
  intro m i
  have h := quad_bound W hw ((F m).integrable i) ((F m).nonneg i)
  apply h.trans
  have hnon := integral_nonneg_of_ae ((F m).nonneg i)
  have hr := hb m i
  calc
    _ ≤ (1 / ((i:ℝ)+1))^2 := by gcongr
    _ = _ := by rw [div_pow,one_pow]

end ClusterAnalysis
