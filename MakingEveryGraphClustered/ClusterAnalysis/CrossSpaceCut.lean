import ClusterAnalysis.RigiditySequence
import Graphon.ForMathlib.UnitIntervalMap

open MeasureTheory Filter Set Topology
open scoped unitInterval
noncomputable section
namespace ClusterAnalysis
variable {α β γ θ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace θ]
variable {μ : Measure α} {ν : Measure β} {ξ : Measure γ} {ρ : Measure θ}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] [IsProbabilityMeasure ρ]

/-- All cut norms obtained by realizing two graphons on a common probability space. -/
def commonCutValues (ξ : Measure γ) [IsProbabilityMeasure ξ] (U : Graphon α μ) (W : Graphon β ν) : Set ℝ :=
  {d | ∃ (φ : γ → α) (ψ : γ → β) (hφ : MeasurePreserving φ ξ μ) (hψ : MeasurePreserving ψ ξ ν),
    d = Graphon.cutNormDiff (Graphon.pullback U φ hφ) (Graphon.pullback W ψ hψ)}

/-- The common-space cut distance, using the unit interval as an atomless
standard source. Every such common source gives the same set of cut norms. -/
def commonCutDistance (U : Graphon α μ) (W : Graphon β ν) : ℝ :=
  sInf (commonCutValues (volume : Measure I) U W)

theorem commonCutDistance_interval (U W : GraphonI) :
    commonCutDistance U W = Graphon.cutDistance U W := rfl

theorem common_values_bdd (U : Graphon α μ) (W : Graphon β ν) : BddBelow (commonCutValues ξ U W) :=
  ⟨0,fun _ ⟨_,_,_,_,h⟩ => h ▸ Graphon.cutNormDiff_nonneg ..⟩

theorem commonCutDistance_nonneg (U : Graphon α μ) (W : Graphon β ν) : 0 ≤ commonCutDistance U W :=
  Real.sInf_nonneg fun _ ⟨_,_,_,_,h⟩ => h ▸ Graphon.cutNormDiff_nonneg ..

private theorem pull_cut_le (U W : Graphon α μ) (e : β ≃ᵐ α) (he : MeasurePreserving e ν μ) :
    Graphon.cutNormDiff (Graphon.pullback U e he) (Graphon.pullback W e he) ≤ Graphon.cutNormDiff U W := by
  let ee := Prod.map (⇑e) (⇑e)
  have hee : MeasurePreserving ee (ν.prod ν) (μ.prod μ) := he.prod he
  have hem : MeasurableEmbedding ee := e.measurableEmbedding.prodMap e.measurableEmbedding
  have rect (S T : Set β) (hS : MeasurableSet S) (hT : MeasurableSet T) :
      Graphon.rectIntegralDiff (Graphon.pullback U e he) (Graphon.pullback W e he) S T =
        Graphon.rectIntegralDiff U W (e '' S) (e '' T) := by
    unfold Graphon.rectIntegralDiff
    have ha : ∀ᵐ p ∂ν.prod ν, p ∈ S ×ˢ T →
      (Graphon.pullback U e he).toAEEqFun p - (Graphon.pullback W e he).toAEEqFun p =
        U.toAEEqFun (ee p)-W.toAEEqFun (ee p) := by
      filter_upwards [Graphon.pullback_ae U e he,Graphon.pullback_ae W e he] with p hu hw _
      rw [hu,hw]; rfl
    rw [setIntegral_congr_ae (hS.prod hT) ha, ← Set.prodMap_image_prod]
    exact (hee.setIntegral_image_emb hem (fun p => U.toAEEqFun p-W.toAEEqFun p) (S ×ˢ T)).symm
  unfold Graphon.cutNormDiff
  apply Real.iSup_le _ (Graphon.cutNormDiff_nonneg U W)
  intro S
  apply Real.iSup_le _ (Graphon.cutNormDiff_nonneg U W)
  intro hS
  apply Real.iSup_le _ (Graphon.cutNormDiff_nonneg U W)
  intro T
  apply Real.iSup_le _ (Graphon.cutNormDiff_nonneg U W)
  intro hT
  rw [rect _ _ hS hT]
  exact Graphon.abs_rectIntegralDiff_le U W (e.measurableEmbedding.measurableSet_image.mpr hS)
    (e.measurableEmbedding.measurableSet_image.mpr hT)

private theorem pull_cut_eq (U W : Graphon α μ) (e : β ≃ᵐ α) (he : MeasurePreserving e ν μ) :
    Graphon.cutNormDiff (Graphon.pullback U e he) (Graphon.pullback W e he) = Graphon.cutNormDiff U W := by
  refine le_antisymm (pull_cut_le U W e he) ?_
  have hs := he.symm e
  have hh (A : Graphon α μ) : (A.pullback e he).pullback e.symm hs=A := by
    apply Graphon.ext
    apply SymmKernel.ext
    apply AEEqFun.ext
    rw [Graphon.pullback_pullback]
    filter_upwards [Graphon.pullback_ae A (⇑e ∘ ⇑e.symm) (he.comp hs)] with p hp
    simpa only [Function.comp_apply,MeasurableEquiv.apply_symm_apply,Prod.mk.eta] using hp
  have h := pull_cut_le (U.pullback e he) (W.pullback e he) e.symm hs
  simpa only [hh] using h

private theorem common_subset (U : Graphon α μ) (W : Graphon β ν) (e : θ ≃ᵐ γ)
    (he : MeasurePreserving e ρ ξ) : commonCutValues ξ U W ⊆ commonCutValues ρ U W := by
  rintro d ⟨φ,ψ,hφ,hψ,rfl⟩
  refine ⟨φ ∘ e,ψ ∘ e,hφ.comp he,hψ.comp he,?_⟩
  simpa only [Graphon.pullback_pullback] using (pull_cut_eq (U.pullback φ hφ) (W.pullback ψ hψ) e he).symm

/-- The cut-norm values in the paper's definition are independent of the choice
of common atomless standard probability space, even for two different target spaces. -/
theorem commonCutValues_independent [StandardBorelSpace γ] [NullSingletonClass ξ]
    (U : Graphon α μ) (W : Graphon β ν) :
    commonCutValues ξ U W = commonCutValues (volume : Measure I) U W := by
  classical
  obtain ⟨h₁⟩ := Graphon.MeasureIso.atomless_standardBorel_mod0MeasureIso_unitInterval γ ξ
  obtain ⟨h₂⟩ := Graphon.MeasureIso.atomless_standardBorel_mod0MeasureIso_unitInterval I volume
  let h₂' : Graphon.MeasureIso.Mod0MeasureIso ℝ I (volume.restrict (Icc 0 1)) volume :=
    ⟨h₂.invFun,h₂.toFun,h₂.measurable_invFun,h₂.measurable_toFun,h₂.map_invFun,h₂.map_toFun,h₂.right_inv_ae,h₂.left_inv_ae⟩
  obtain ⟨e,he,_,_⟩ := (h₁.trans h₂').toMeasurableEquiv
  exact Set.Subset.antisymm (common_subset U W e.symm (he.symm e)) (common_subset U W e he)

theorem commonCutDistance_using [StandardBorelSpace γ] [NullSingletonClass ξ]
    (U : Graphon α μ) (W : Graphon β ν) : commonCutDistance U W = sInf (commonCutValues ξ U W) := by
  rw [commonCutValues_independent U W]; rfl

theorem common_values_nonempty [StandardBorelSpace α] [StandardBorelSpace β]
    (U : Graphon α μ) (W : Graphon β ν) : (commonCutValues (volume : Measure I) U W).Nonempty := by
  letI := nonempty_of_isProbabilityMeasure μ
  letI := nonempty_of_isProbabilityMeasure ν
  obtain ⟨φ,hφ⟩ := μ.exists_measurePreserving_from_unitInterval
  obtain ⟨ψ,hψ⟩ := ν.exists_measurePreserving_from_unitInterval
  exact ⟨_,φ,ψ,hφ,hψ,rfl⟩

/-- The paper's counting lemma for graphons on two different probability spaces. -/
theorem homDensity_common_cut [StandardBorelSpace α] [StandardBorelSpace β]
    {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (U : Graphon α μ) (W : Graphon β ν) :
    |Graphon.homDensity F U-Graphon.homDensity F W| ≤ (F.edgeFinset.card:ℝ)*commonCutDistance U W := by
  let S := commonCutValues (volume : Measure I) U W
  have hn : S.Nonempty := common_values_nonempty U W
  have hh (r : ℝ) (hr : r ∈ S) : |Graphon.homDensity F U-Graphon.homDensity F W| ≤ (F.edgeFinset.card:ℝ)*r := by
    rcases hr with ⟨φ,ψ,hφ,hψ,rfl⟩
    simpa only [Graphon.homDensity_pullback_mp] using Graphon.homDensity_sub_le F (U.pullback φ hφ) (W.pullback ψ hψ)
  by_cases hcard : F.edgeFinset.card=0
  · obtain ⟨r,hr⟩ := hn
    simpa [hcard] using hh r hr
  · have hp : 0 < (F.edgeFinset.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    rw [mul_comm, ← div_le_iff₀ hp]
    exact le_csInf hn (fun r hr => (div_le_iff₀ hp).mpr (by simpa only [mul_comm r] using hh r hr))

/-- Both manuscript continuity bounds hold for different underlying spaces. -/
theorem densities_common_cut [StandardBorelSpace α] [StandardBorelSpace β]
    (U : Graphon α μ) (W : Graphon β ν) :
    |graphonTau U-graphonTau W| ≤ (9/2)*commonCutDistance U W ∧
    |graphonQ U-graphonQ W| ≤ (5/2)*commonCutDistance U W := by
  have lower (a C : ℝ) (hC : 0<C)
      (h : ∀ r ∈ commonCutValues (volume : Measure I) U W, a ≤ C*r) :
      a ≤ C*commonCutDistance U W := by
    rw [mul_comm, ← div_le_iff₀ hC]
    exact le_csInf (common_values_nonempty U W) fun r hr =>
      (div_le_iff₀ hC).mpr (by simpa only [mul_comm r] using h r hr)
  constructor
  · apply lower _ _ (by norm_num)
    rintro _ ⟨φ,ψ,hφ,hψ,rfl⟩
    simpa only [graphonTau_pullback] using tau_cutNorm_lipschitz (U.pullback φ hφ) (W.pullback ψ hψ)
  · apply lower _ _ (by norm_num)
    rintro _ ⟨φ,ψ,hφ,hψ,rfl⟩
    have h := q_cutNorm_lipschitz (U.pullback φ hφ) (W.pullback ψ hψ)
    rw [graphonQ_pullback,graphonQ_pullback] at h
    linarith [Graphon.cutNormDiff_nonneg (U.pullback φ hφ) (W.pullback ψ hψ)]

end ClusterAnalysis
