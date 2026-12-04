import ClusterAnalysis.UnequalBlocks
import ClusterAnalysis.DensityAttainable
import Graphon.ForMathlib.UnitIntervalMap
import Mathlib.Probability.ProbabilityMassFunction.Constructions

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace ClusterAnalysis

/-- A prescribed finite probability vector occurs as the block masses of
a measurable partition of the unit interval. -/
theorem exists_label_masses {k : ℕ} (x : Fin k → ℝ) (h0 : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1) :
    ∃ c : I → Fin k, Measurable c ∧ ∀ i, volume.real (c ⁻¹' {i}) = x i := by
  have hn : Nonempty (Fin k) := by
    by_contra! h
    haveI : IsEmpty (Fin k) := h
    simp at h1
  let p := PMF.ofFintype (fun i => ENNReal.ofReal (x i)) (by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => h0 i),h1]; simp)
  obtain ⟨c,hc⟩ := p.toMeasure.exists_measurePreserving_from_unitInterval
  refine ⟨c,hc.measurable,fun i => ?_⟩
  rw [Measure.real,hc.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    p.toMeasure_apply_singleton i (measurableSet_singleton i)]
  exact ENNReal.toReal_ofReal (h0 i)

/-- Every feasible block profile yields genuine graphs of all sufficiently
large orders attaining its predicted pair of asymptotic densities. -/
theorem block_moments_attainable {k : ℕ} (x : Fin k → ℝ) (h0 : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1) :
    AttainableDensities ((∑ i, (x i)^2)/4) ((∑ i, (x i)^3)/16) := by
  obtain ⟨c,hc,hm⟩ := exists_label_masses x h0 h1
  let W := bundle volume (balancedKernel c) (measurable_balancedKernel hc) (balancedKernel_symm _) (balancedKernel_unit _)
  apply (attainable_iff_graphon ..).mpr
  refine ⟨W,?_⟩
  have hW : W.toAEEqFun =ᵐ[volume.prod volume] balancedKernel c := bundle_ae ..
  unfold graphonTau graphonQ
  rw [tau_congr_kernel hW,q_congr_kernel hW]
  simpa only [hm] using unequal_block_values (μ := volume) c hc

end ClusterAnalysis
