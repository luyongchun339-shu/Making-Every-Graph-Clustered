import ClusterAnalysis.NoBlockDichotomy
import ClusterAnalysis.NoBlockRemoval
import ClusterAnalysis.OptimalEquality

open MeasureTheory Filter Set
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- At equality there is an optimal hard partition all of whose nondust blocks
are cliques, provided one starts with an optimal hard partition. -/
theorem exists_optimal_cliqueFibers (W : α × α → ℝ) (hm : Measurable W)
    (hw : ∀ p, W p ∈ Icc (0:ℝ) 1) (hs : ∀ x y, W (x,y)=W (y,x))
    (b : α → Option ℕ) (hb : Measurable b)
    (ho : cost μ W (hardPart μ b hb) = tau μ W) (he : q μ W=(tau μ W)^2) :
    ∃ (b' : α → Option ℕ) (hb' : Measurable b'),
      cost μ W (hardPart μ b' hb') = tau μ W ∧ cliqueFibers μ W b' := by
  obtain ⟨hd,hmv⟩ := hard_optimal_equality W hm hw b hb hs ho he
  have hmove : ∀ᵐ v ∂μ, ∀ j, ∀ᵐ x ∂μ,
      0 < labelMass (movePart μ b hb v .single W hm (fun y => hw (v,y))) j x →
      fracError μ W (movePart μ b hb v .single W hm (fun y => hw (v,y))) j x = 2*tau μ W := by
    filter_upwards [hmv .single] with v hv
    unfold delta at hv
    exact optimal_fractional_errors W hm hw hs _ ((sub_eq_zero.mp hv).trans ho) he
  obtain ⟨b',hb',hc,hcl⟩ := remove_half_fibers W hm hw b hb
    (block_dichotomy W hm hw b hb hs hd hmove)
  exact ⟨b',hb',hc.trans ho,hcl⟩

end ClusterAnalysis
