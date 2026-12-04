import ClusterAnalysis.RigiditySequence

open MeasureTheory Filter Set
noncomputable section
namespace ClusterAnalysis.Completion
variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

instance probability : IsProbabilityMeasure μ.completion := ⟨by change μ Set.univ=1; exact measure_univ⟩

/-- Forget completion of the source σ-algebra. -/
def forget : NullMeasurableSpace α μ → α := id

omit [IsProbabilityMeasure μ] in
theorem forget_mp : MeasurePreserving (forget μ) μ.completion μ := by
  have hm : Measurable (forget μ) := fun _s hs => hs.nullMeasurableSet
  refine ⟨hm,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  rfl

/-- Any product-measurable function on the completed space admits an original
product-measurable representative on the completed product measure. -/
theorem kernel_version (W : NullMeasurableSpace α μ × NullMeasurableSpace α μ → ℝ) (hm : Measurable W) :
    ∃ V : α × α → ℝ, Measurable V ∧ W =ᵐ[μ.completion.prod μ.completion]
      (V ∘ Prod.map (forget μ) (forget μ)) := by
  have hf : @Measurable (NullMeasurableSpace (α×α) (μ.prod μ)) (NullMeasurableSpace α μ) NullMeasurableSpace.instMeasurableSpace NullMeasurableSpace.instMeasurableSpace (fun p => p.1) := by
    intro s hs
    let t : Set α := s
    have ht : NullMeasurableSet t μ := hs
    change NullMeasurableSet ((Prod.fst : α×α → α) ⁻¹' t) (μ.prod μ)
    simpa only [Set.prod_univ] using ht.prod (MeasurableSet.univ.nullMeasurableSet (μ:=μ))
  have hg : @Measurable (NullMeasurableSpace (α×α) (μ.prod μ)) (NullMeasurableSpace α μ) NullMeasurableSpace.instMeasurableSpace NullMeasurableSpace.instMeasurableSpace (fun p => p.2) := by
    intro s hs
    let t : Set α := s
    have ht : NullMeasurableSet t μ := hs
    change NullMeasurableSet ((Prod.snd : α×α → α) ⁻¹' t) (μ.prod μ)
    simpa only [Set.univ_prod] using (MeasurableSet.univ.nullMeasurableSet (μ:=μ)).prod ht
  have hnull : NullMeasurable (fun p : α×α => W (p.1,p.2)) (μ.prod μ) := hm.comp (hf.prodMk hg)
  have ha := hnull.aemeasurable
  exact ⟨_,ha.measurable_mk,((forget_mp μ).prod (forget_mp μ)).quasiMeasurePreserving.ae ha.ae_eq_mk⟩

/-- Existence of a minimizing fractional partition on the completed space itself. -/
theorem exists_optimal [MeasurableSpace.CountablyGenerated α]
    (W : NullMeasurableSpace α μ × NullMeasurableSpace α μ → ℝ) (hm : Measurable W)
    (hw : ∀ᵐ p ∂μ.completion.prod μ.completion, W p ∈ Icc (0:ℝ) 1) :
    ∃ f : FractionalPartition (NullMeasurableSpace α μ) μ.completion,
      cost μ.completion W f = tau μ.completion W := by
  obtain ⟨V,hV,h⟩ := kernel_version μ W hm
  let A (p : α×α) := max 0 (min 1 (V p))
  have hA : Measurable A := measurable_const.max (measurable_const.min hV)
  have hB (p : α×α) : A p ∈ Icc (0:ℝ) 1 := ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  have ha : W =ᵐ[μ.completion.prod μ.completion] A ∘ Prod.map (forget μ) (forget μ) := by
    filter_upwards [h,hw] with p hp hu
    change W p=V _ at hp
    simp only [Function.comp_apply,A,←hp,min_eq_right hu.2,max_eq_right hu.1]
  obtain ⟨f,hf⟩ := ClusterAnalysis.exists_optimal μ A hA (.of_forall hB)
  exact ⟨f.pull (forget_mp μ),by rw [cost_congr_kernel ha,cost_pull (forget_mp μ) _ hA,hf,
    tau_congr_kernel ha,tau_pullback (forget_mp μ) _ hA]⟩

/-- A graphon on the completed probability space is an actual pullback of an
ordinary measurable graphon on the uncompleted space. -/
theorem graphon_version (W : Graphon (NullMeasurableSpace α μ) μ.completion) :
    ∃ V : Graphon α μ, W = Graphon.pullback V (forget μ) (forget_mp μ) := by
  obtain ⟨Y,hm,h⟩ := kernel_version μ (repr W) (measurable_repr W)
  let A (p : α×α) := max 0 (min 1 ((Y p + Y p.swap)/2))
  have hA : Measurable A := by dsimp [A]; fun_prop
  have hB (p : α×α) : A p ∈ Icc (0:ℝ) 1 := ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  have hS (x y : α) : A (x,y)=A (y,x) := by simp [A,add_comm]
  let V := bundle μ A hA hS hB
  have hV : V.toAEEqFun =ᵐ[μ.prod μ] A := bundle_ae _ _ _ _
  refine ⟨V,?_⟩
  apply Graphon.ext
  apply SymmKernel.ext
  apply AEEqFun.ext
  filter_upwards [repr_ae W,h,ae_prod_swap h,Graphon.pullback_ae V (forget μ) (forget_mp μ),
    ((forget_mp μ).prod (forget_mp μ)).quasiMeasurePreserving.ae hV] with p hp hy hys hv hval
  rcases p with ⟨x,y⟩
  change repr W (x,y)=Y (forget μ x,forget μ y) at hy
  change repr W (y,x)=Y (forget μ y,forget μ x) at hys
  change V.toAEEqFun (forget μ x,forget μ y) = A (forget μ x,forget μ y) at hval
  have hu := repr_unit W (x,y)
  rw [←hp,hv,hval]
  dsimp only [A,Prod.swap]
  rw [←hy,←hys,repr_symm W y x]
  simp only [show (repr W (x,y)+repr W (x,y))/2=repr W (x,y) by ring,
    min_eq_right hu.2,max_eq_right hu.1]

/-- The completed-space graphon itself has a measurable equal-mass partition
at positive equality. Its labels may be taken Borel on the underlying space. -/
theorem positive_equality_partition [MeasurableSpace.CountablyGenerated α]
    (W : Graphon (NullMeasurableSpace α μ) μ.completion)
    (ht : 0<graphonTau W) (he : graphonQ W=(graphonTau W)^2) :
    ∃ (k : ℕ) (_ : 0<k) (c : α → Fin k), Measurable c ∧
      (∀ i, μ.completion.real ((c ∘ forget μ) ⁻¹' {i})=1/(k:ℝ)) ∧
      W.toAEEqFun =ᵐ[μ.completion.prod μ.completion] balancedKernel (c ∘ forget μ) ∧
      graphonTau W=1/(4*(k:ℝ)) := by
  obtain ⟨V,rfl⟩ := graphon_version μ W
  rw [graphonTau_pullback] at ht he ⊢
  rw [graphonQ_pullback] at he
  obtain ⟨k,hk,c,hc,hcm,hb,hτ⟩ := ClusterAnalysis.positive_equality_partition V ht he
  refine ⟨k,hk,c,hc,hcm,?_,hτ⟩
  filter_upwards [Graphon.pullback_ae V (forget μ) (forget_mp μ),
    ((forget_mp μ).prod (forget_mp μ)).quasiMeasurePreserving.ae hb] with p hp hq
  exact hp.trans hq

/-- A kernel measurable for the further completion of the square also has an
optimal partition on the completed one-dimensional probability space. -/
theorem exists_optimal_completed_square [MeasurableSpace.CountablyGenerated α]
    (W : NullMeasurableSpace α μ × NullMeasurableSpace α μ → ℝ)
    (hm : NullMeasurable W (μ.completion.prod μ.completion))
    (hw : ∀ᵐ p ∂μ.completion.prod μ.completion, W p ∈ Icc (0:ℝ) 1) :
    ∃ f : FractionalPartition (NullMeasurableSpace α μ) μ.completion,
      cost μ.completion W f = tau μ.completion W := by
  have h := hm.aemeasurable
  have hu : ∀ᵐ p ∂μ.completion.prod μ.completion, h.mk W p ∈ Icc (0:ℝ) 1 := by
    filter_upwards [h.ae_eq_mk,hw] with p he hp using he ▸ hp
  obtain ⟨f,hf⟩ := exists_optimal μ (h.mk W) h.measurable_mk hu
  exact ⟨f,(cost_congr_kernel h.ae_eq_mk f).trans (hf.trans (tau_congr_kernel h.ae_eq_mk).symm)⟩

/-- On the completed square one can start with an a.e.-symmetric
completion-measurable function, directly using its own real integrals. -/
theorem rigidity_completed_square [MeasurableSpace.CountablyGenerated α]
    (W : NullMeasurableSpace α μ × NullMeasurableSpace α μ → ℝ)
    (hm : NullMeasurable W (μ.completion.prod μ.completion))
    (hw : ∀ᵐ p ∂μ.completion.prod μ.completion, W p ∈ Icc (0:ℝ) 1)
    (hs : ∀ᵐ p ∂μ.completion.prod μ.completion, W p.swap=W p)
    (ht : 0<tau μ.completion W) (he : q μ.completion W=(tau μ.completion W)^2) :
    ∃ (k : ℕ) (_ : 0<k) (c : α → Fin k), Measurable c ∧
      (∀ i, μ.completion.real ((c ∘ forget μ) ⁻¹' {i})=1/(k:ℝ)) ∧
      W =ᵐ[μ.completion.prod μ.completion] balancedKernel (c ∘ forget μ) ∧
      tau μ.completion W=1/(4*(k:ℝ)) := by
  let F := AEEqFun.mk W hm.aemeasurable.aestronglyMeasurable
  have hF : F =ᵐ[μ.completion.prod μ.completion] W := AEEqFun.coeFn_mk _ _
  let A : Graphon (NullMeasurableSpace α μ) μ.completion :=
    { toAEEqFun := F
      symm' := by filter_upwards [hF,ae_prod_swap hF,hs] with p h₁ h₂ h₃ using h₂.trans (h₃.trans h₁.symm)
      ae_mem_Icc := by filter_upwards [hF,hw] with p hp hb using hp ▸ hb }
  have hA : A.toAEEqFun =ᵐ[μ.completion.prod μ.completion] W := hF
  have hτ : graphonTau A=tau μ.completion W := tau_congr_kernel hA
  have hq : graphonQ A=q μ.completion W := q_congr_kernel hA
  obtain ⟨k,hk,c,hc,hcm,hb,hv⟩ := positive_equality_partition μ A (hτ ▸ ht) (by rw [hτ,hq,he])
  exact ⟨k,hk,c,hc,hcm,hA.symm.trans hb,hτ.symm.trans hv⟩

end ClusterAnalysis.Completion
