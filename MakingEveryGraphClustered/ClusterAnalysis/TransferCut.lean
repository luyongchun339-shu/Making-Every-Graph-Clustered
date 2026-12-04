import Graphon.CutDistance
import ClusterAnalysis.Transfer

open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section
namespace ClusterAnalysis.Transfer

def Rounded {n k : ℕ} (G : Fin n → Fin n → ℝ) (b : Fin n → Fin k) (e : ℝ) : Prop :=
  (∀ i, |(n:ℝ)⁻¹ * ((Finset.univ.filter fun a => b a=i).card:ℝ) - (k:ℝ)⁻¹| ≤ 4*(k:ℝ)^2*e) ∧
  (∀ s t : Finset (Fin n),
    |((n:ℝ)⁻¹)^2 * ∑ a ∈ s, ∑ d ∈ t, (G a d-half (b a) (b d))| ≤ (1+4*(k:ℝ)^2)*e)

private theorem preimage_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → Ω}
    (hf : MeasurePreserving f μ μ) {m : ℕ} (u : Ω → Fin m) (hu : Measurable u) (i : Fin m) :
    μ.real ((u ∘ f) ⁻¹' {i}) = μ.real (u ⁻¹' {i}) := by
  simp only [measureReal_def,preimage_comp]
  rw [←hf.map_eq,Measure.map_apply hf.measurable (hu (measurableSet_singleton i)),hf.map_eq]

private theorem pullback_repr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (U : Graphon Ω μ) (h : Ω × Ω → ℝ) (hh : U.toAEEqFun =ᵐ[μ.prod μ] h)
    (f : Ω → Ω) (hf : MeasurePreserving f μ μ) :
    (Graphon.pullback U f hf).toAEEqFun =ᵐ[μ.prod μ] h ∘ Prod.map f f := by
  have hp : MeasurePreserving (Prod.map f f) (μ.prod μ) (μ.prod μ) :=
    ⟨hf.measurable.prodMap hf.measurable,by
      rw [←Measure.map_prod_map _ _ hf.measurable hf.measurable,hf.map_eq]⟩
  filter_upwards [Graphon.pullback_ae U f hf,hp.quasiMeasurePreserving.ae hh] with z hz hz₂
  exact hz.trans hz₂

/-- A strict cut-distance bound between a finite adjacency graphon and any
balanced model produces an actual partition of the finite vertex set. -/
theorem round_cutDistance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n k : ℕ} (hk : 0<k) (U W : Graphon Ω μ)
    (v : Ω → Fin n) (hv : Measurable v) (hmv : ∀ a, μ.real (v ⁻¹' {a}) = (n:ℝ)⁻¹)
    (c : Ω → Fin k) (hc : Measurable c) (hmc : ∀ i, μ.real (c ⁻¹' {i}) = (k:ℝ)⁻¹)
    (G : Fin n → Fin n → ℝ) (hU : U.toAEEqFun =ᵐ[μ.prod μ] fun z => G (v z.1) (v z.2))
    (hW : W.toAEEqFun =ᵐ[μ.prod μ] fun z => half (c z.1) (c z.2))
    (e : ℝ) (he : Graphon.cutDistance U W < e) :
    ∃ b : Fin n → Fin k, Rounded G b e := by
  obtain ⟨d, ⟨f,g,hf,hg,rfl⟩,hfg⟩ := exists_lt_of_csInf_lt (Graphon.cutDistance_set_nonempty U W) he
  apply round_common_space μ hk (v ∘ f) (hv.comp hf.measurable) (fun a => (preimage_mass μ hf v hv a).trans (hmv a))
      (c ∘ g) (hc.comp hg.measurable) (fun i => (preimage_mass μ hg c hc i).trans (hmc i)) G e
  intro s t hs ht
  have h₁ := pullback_repr U _ hU f hf
  have h₂ := pullback_repr W _ hW g hg
  have h3 := Graphon.abs_rectIntegralDiff_le (Graphon.pullback U f hf) (Graphon.pullback W g hg) hs ht
  have h4 := integral_congr_ae (ae_restrict_of_ae (s:=s ×ˢ t) (h₁.sub h₂))
  change |∫ z in s ×ˢ t, ((Graphon.pullback U f hf).toAEEqFun z - (Graphon.pullback W g hg).toAEEqFun z) ∂μ.prod μ| ≤ _ at h3
  exact (le_of_eq (congrArg abs h4.symm)).trans (h3.trans hfg.le)

end ClusterAnalysis.Transfer
