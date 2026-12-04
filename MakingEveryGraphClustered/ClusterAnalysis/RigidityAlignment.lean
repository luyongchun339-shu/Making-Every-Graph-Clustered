import ClusterAnalysis.RigidityModel

open MeasureTheory Filter Set
open scoped unitInterval
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

def labelPartition {k : ℕ} (c : α → Fin k) (hc : Measurable c) :
    MeasurablePartition α μ := by
  classical
  let fibers := fun i : Fin k => c ⁻¹' {i}
  refine ⟨Finset.univ.image fibers, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
    exact hc (measurableSet_singleton i)
  · intro S hS T hT hst
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hT
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hst (congrArg fibers (hi.symm.trans hj))
  · exact .of_forall fun x => ⟨fibers (c x), Finset.mem_image_of_mem _ (Finset.mem_univ _),rfl⟩

omit [IsProbabilityMeasure μ] in
theorem fibers_injective {k : ℕ} (hk : 0<k) (c : α → Fin k)
    (h : ∀ i, μ.real (c ⁻¹' {i}) = 1/(k:ℝ)) :
    Function.Injective fun i : Fin k => c ⁻¹' {i} := by
  intro i j hij
  have hpos : 0 < μ.real (c ⁻¹' {i}) := by rw [h]; positivity
  have hne : (c ⁻¹' {i}).Nonempty := by
    by_contra! hh
    simp [hh] at hpos
  obtain ⟨x,hx⟩ := hne
  change c ⁻¹' {i} = c ⁻¹' {j} at hij
  have hy : x ∈ c ⁻¹' {j} := hij ▸ hx
  exact hx.symm.trans hy

/-- A measure-preserving relabeling aligns the two equal-volume labelings. -/
theorem balanced_relabel [StandardBorelSpace α] [NullSingletonClass μ]
    {k : ℕ} (hk : 0<k) (c d : α → Fin k) (hc : Measurable c) (hd : Measurable d)
    (hcm : ∀ i, μ.real (c ⁻¹' {i}) = 1/(k:ℝ))
    (hdm : ∀ i, μ.real (d ⁻¹' {i}) = 1/(k:ℝ)) :
    ∃ (e : α ≃ᵐ α) (he : MeasurePreserving e μ μ),
      bundle μ (balancedKernel c) (measurable_balancedKernel hc) (balancedKernel_symm _) (balancedKernel_unit _) =
      Graphon.pullback (bundle μ (balancedKernel d) (measurable_balancedKernel hd)
        (balancedKernel_symm _) (balancedKernel_unit _)) e he := by
  classical
  let S := fun i : Fin k => c ⁻¹' {i}
  let T := fun i : Fin k => d ⁻¹' {i}
  have hs (i : Fin k) : S i ∈ (labelPartition (μ := μ) c hc).parts :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have ht (i : Fin k) : T i ∈ (labelPartition (μ := μ) d hd).parts :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have heq (i : Fin k) : μ (S i) = μ (T i) :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      ((hcm i).trans (hdm i).symm)
  obtain ⟨e,he,hm⟩ := Graphon.MeasurePreserving.exists_controlled_cell_alignment
    (labelPartition c hc) (labelPartition d hd) S T hs ht (fibers_injective hk c hcm)
    (fibers_injective hk d hdm) heq
  have hh : ∀ᵐ x ∂μ, d (e x) = c x := by
    filter_upwards [ae_all_iff.mpr hm] with x hx
    exact hx (c x) rfl
  let U := bundle μ (balancedKernel c) (measurable_balancedKernel hc) (balancedKernel_symm _) (balancedKernel_unit _)
  let V := bundle μ (balancedKernel d) (measurable_balancedKernel hd) (balancedKernel_symm _) (balancedKernel_unit _)
  have hu : U.toAEEqFun =ᵐ[μ.prod μ] balancedKernel c := bundle_ae _ _ _ _
  have hv : V.toAEEqFun =ᵐ[μ.prod μ] balancedKernel d := bundle_ae _ _ _ _
  have huv : U = Graphon.pullback V e he := by
    apply Graphon.ext
    apply SymmKernel.ext
    apply AEEqFun.ext
    filter_upwards [hu, (he.prod he).quasiMeasurePreserving.ae hv, Graphon.pullback_ae V e he,
      Measure.quasiMeasurePreserving_fst.ae hh, Measure.quasiMeasurePreserving_snd.ae hh] with p h₁ h₂ h₃ h₄ h₅
    change V.toAEEqFun (e p.1,e p.2) = balancedKernel d (e p.1,e p.2) at h₂
    change d (e p.1) = c p.1 at h₄
    change d (e p.2) = c p.2 at h₅
    rw [h₁,h₃,h₂]
    simp only [balancedKernel,h₄,h₅]
  exact ⟨e,he,huv⟩

/-- Equal-volume labelings of a standard atomless probability space give cut-identical models. -/
theorem balanced_cut_zero [StandardBorelSpace α] [NullSingletonClass μ]
    {k : ℕ} (hk : 0<k) (c d : α → Fin k) (hc : Measurable c) (hd : Measurable d)
    (hcm : ∀ i, μ.real (c ⁻¹' {i}) = 1/(k:ℝ))
    (hdm : ∀ i, μ.real (d ⁻¹' {i}) = 1/(k:ℝ)) :
    Graphon.cutDistance
      (bundle μ (balancedKernel c) (measurable_balancedKernel hc) (balancedKernel_symm _) (balancedKernel_unit _))
      (bundle μ (balancedKernel d) (measurable_balancedKernel hd) (balancedKernel_symm _) (balancedKernel_unit _)) = 0 := by
  obtain ⟨e,he,huv⟩ := balanced_relabel hk c d hc hd hcm hdm
  rw [Graphon.cutDistance_symm,huv]
  exact Graphon.cutDistance_pullback_eq_zero _ e he

/-- Any representative with the balanced diagonal block form is cut-equivalent to the
canonical equal-interval representative. -/
theorem cut_zero_canonical {k : ℕ} [NeZero k] (W : GraphonI) (c : I → Fin k)
    (hc : Measurable c) (hcm : ∀ i, volume.real (c ⁻¹' {i}) = 1/(k:ℝ))
    (hw : W.toAEEqFun =ᵐ[volume.prod volume] balancedKernel c) :
    Graphon.cutDistance W (canonicalModel k) = 0 := by
  have hu : W = bundle volume (balancedKernel c) (measurable_balancedKernel hc) (balancedKernel_symm _) (balancedKernel_unit _) := by
    apply Graphon.ext
    apply SymmKernel.ext
    exact AEEqFun.ext (hw.trans (bundle_ae _ _ _ _).symm)
  rw [hu]
  exact balanced_cut_zero (NeZero.pos k) c (canonicalLabel k) hc (measurable_canonicalLabel k)
    hcm (canonicalLabel_mass k)

end ClusterAnalysis
