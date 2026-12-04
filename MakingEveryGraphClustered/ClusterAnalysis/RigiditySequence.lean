import ClusterAnalysis.NoBlocks
import ClusterAnalysis.RigiditySequenceCore

open MeasureTheory Filter Set Topology
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- Positive equality in the genuine graphon inequality forces exactly the
finite balanced half-density models, with no optimality or regularity assumption. -/
theorem positive_equality_partition [MeasurableSpace.CountablyGenerated α]
    (W : Graphon α μ) (ht : 0 < graphonTau W) (he : graphonQ W=(graphonTau W)^2) :
    ∃ (k : ℕ) (_ : 0<k) (c : α → Fin k), Measurable c ∧
      (∀ i, μ.real (c ⁻¹' {i})=1/(k:ℝ)) ∧
      W.toAEEqFun =ᵐ[μ.prod μ] balancedKernel c ∧ graphonTau W=1/(4*(k:ℝ)) := by
  have ht' : tau μ (repr W) = graphonTau W := tau_congr_kernel (repr_ae W)
  have hq' : q μ (repr W) = graphonQ W := q_congr_kernel (repr_ae W)
  have hpos : 0 < tau μ (repr W) := ht' ▸ ht
  have hsharp : q μ (repr W)=(tau μ (repr W))^2 := by rw [ht',hq',he]
  obtain ⟨hd,hr⟩ := graphon_no_blocks _ (measurable_repr W) (repr_unit W) (repr_symm W) hsharp hpos
  obtain ⟨k,hk,c,hc,hcm,hval,hkval⟩ := graphon_rigidity μ _ (measurable_repr W)
    (repr_unit W) (repr_symm W) hpos hd hr hsharp
  exact ⟨k,hk,c,hc,hcm,(repr_ae W).symm.trans hval,ht'.symm.trans hkval⟩

theorem positive_equality_canonical (W : GraphonI) (ht : 0<graphonTau W)
    (he : graphonQ W=(graphonTau W)^2) :
    ∃ (k : ℕ) (hk : 0<k), graphonTau W=1/(4*(k:ℝ)) ∧
      Graphon.cutDistance W (@canonicalModel k ⟨hk.ne'⟩) = 0 := by
  obtain ⟨k,hk,c,hc,hm,hw,hv⟩ := positive_equality_partition W ht he
  letI : NeZero k := ⟨hk.ne'⟩
  exact ⟨k,hk,hv,cut_zero_canonical W c hc hm hw⟩

/-- The whole graphon sequence converges in cut distance to the unique
balanced model selected by its limiting edit density. -/
theorem graphon_sequence_forward (W : ℕ → GraphonI) {δ : ℝ} (hδ : 0<δ)
    (ht : Tendsto (graphonTau ∘ W) atTop (𝓝 δ)) (hq : Tendsto (graphonQ ∘ W) atTop (𝓝 (δ^2))) :
    ∃ (k : ℕ) (hk : 0<k), δ=1/(4*(k:ℝ)) ∧
      Tendsto (fun n => Graphon.cutDistance (W n) (@canonicalModel k ⟨hk.ne'⟩)) atTop (𝓝 0) := by
  apply classified_limits_converge W ht hq
  intro V hv hvq
  subst δ
  exact positive_equality_canonical V hδ hvq

/-- Positive extremal density and balanced-model convergence are equivalent for
sequences of graphons. -/
theorem graphon_sequence_iff (W : ℕ → GraphonI) {δ : ℝ} (hδ : 0<δ) :
    (Tendsto (graphonTau ∘ W) atTop (𝓝 δ) ∧ Tendsto (graphonQ ∘ W) atTop (𝓝 (δ^2))) ↔
    ∃ (k : ℕ) (hk : 0<k), δ=1/(4*(k:ℝ)) ∧
      Tendsto (fun n => Graphon.cutDistance (W n) (@canonicalModel k ⟨hk.ne'⟩)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨ht,hq⟩
    exact graphon_sequence_forward W hδ ht hq
  · rintro ⟨k,hk,rfl,h⟩
    letI : NeZero k := ⟨hk.ne'⟩
    have hh := cut_convergence_densities h
    have hv := canonicalModel_values k
    rw [hv.1,hv.2] at hh
    convert hh using 3
    ring

end ClusterAnalysis
