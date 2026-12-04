import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal

namespace ClusterAnalysis

/-- Simultaneous subsequence extraction from countably many bounded
sequences in a separable real Hilbert space. Compactness of the countable
product replaces an explicit recursive diagonal extraction. -/
theorem weak_subsequence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : ℕ → ℕ → E) (hb : ∀ m i, ‖u m i‖ ≤ 1) :
    ∃ (g : ℕ → E) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i v, Tendsto (fun m => ⟪u (φ m) i, v⟫_ℝ) atTop (𝓝 ⟪g i, v⟫_ℝ) := by
  let B : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have hc : IsCompact B := WeakDual.isCompact_closedBall 0 1
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hc
  letI : TopologicalSpace.MetrizableSpace B := WeakDual.metrizable_of_isCompact ℝ E B hc
  let U (m i : ℕ) : B := ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (u m i)), by
    change dist ((InnerProductSpace.toDual ℝ E) (u m i)) 0 ≤ 1
    simpa using hb m i⟩
  obtain ⟨D, φ, hφ, h⟩ := CompactSpace.tendsto_subseq U
  refine ⟨fun i => (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual (D i).val), φ, hφ, ?_⟩
  intro i v
  have hi := (continuous_apply i).continuousAt.tendsto.comp h
  have hv := ((WeakDual.eval_continuous (𝕜 := ℝ) v).comp continuous_subtype_val).continuousAt.tendsto.comp hi
  simp only [InnerProductSpace.toDual_symm_apply]
  exact hv

/-- A single summable bound controls the full quadratic cost along the
diagonal subsequence when block weights have been sorted. -/
theorem sorted_tsum_tendsto {I : Type*} {l : Filter I} (q : I → ℕ → ℝ) (g : ℕ → ℝ)
    (h : ∀ i, Tendsto (fun m => q m i) l (𝓝 (g i)))
    (hb : ∀ m i, |q m i| ≤ 1 / ((i:ℝ)+1)^2) :
    Tendsto (fun m => ∑' i, q m i) l (𝓝 (∑' i, g i)) := by
  apply tendsto_tsum_of_dominated_convergence (bound := fun i : ℕ => 1 / ((i:ℝ)+1)^2) _ h
  · exact Eventually.of_forall (fun m i => by simpa using hb m i)
  · have hs := (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
    have ht := (summable_nat_add_iff (f := fun i : ℕ => ((i:ℝ)^2)⁻¹) 1).2 hs
    simpa [one_div] using ht

end ClusterAnalysis
