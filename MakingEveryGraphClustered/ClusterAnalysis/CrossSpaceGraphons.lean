import ClusterAnalysis.CrossSpaceCut

open MeasureTheory Filter Set Topology
open scoped unitInterval
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

private theorem common_le_after_pull (W : Graphon α μ) (V : GraphonI)
    (φ : I → α) (hφ : MeasurePreserving φ volume μ) :
    commonCutDistance W V ≤ Graphon.cutDistance (Graphon.pullback W φ hφ) V := by
  apply le_csInf (Graphon.cutDistance_set_nonempty _ _)
  rintro _ ⟨f,g,hf,hg,rfl⟩
  apply csInf_le (common_values_bdd W V)
  exact ⟨φ ∘ f,g,hφ.comp hf,hg,by rw [Graphon.pullback_pullback]⟩

/-- Compactness for sequences on varying standard probability spaces. The limit
lives on the ordinary Lebesgue unit interval and the distance uses common pullbacks. -/
theorem varying_graphon_compact (X : ℕ → Type*) [∀ n, MeasurableSpace (X n)]
    [∀ n, StandardBorelSpace (X n)] (m : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (m n)]
    (W : ∀ n, Graphon (X n) (m n)) :
    ∃ (V : GraphonI) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (fun n => commonCutDistance (W (s n)) V) atTop (𝓝 0) := by
  letI (n : ℕ) : Nonempty (X n) := nonempty_of_isProbabilityMeasure (m n)
  choose φ hφ using fun n => (m n).exists_measurePreserving_from_unitInterval
  obtain ⟨V,s,hs,h⟩ := graphon_cut_subsequence (fun n => Graphon.pullback (W n) (φ n) (hφ n))
  exact ⟨V,s,hs,squeeze_zero (fun _ => commonCutDistance_nonneg ..)
    (fun n => common_le_after_pull (W (s n)) V (φ (s n)) (hφ (s n))) h⟩

/-- Two explicit measure-preserving maps from one unit interval identify a
balanced graphon on a general space with the canonical interval-block model. -/
theorem balanced_common_representation [StandardBorelSpace α] {k : ℕ} [NeZero k]
    (W : Graphon α μ) (c : α → Fin k) (hc : Measurable c)
    (hm : ∀ i, μ.real (c ⁻¹' {i})=1/(k:ℝ)) (hw : W.toAEEqFun =ᵐ[μ.prod μ] balancedKernel c) :
    ∃ (φ : I → α) (ψ : I → I) (hφ : MeasurePreserving φ volume μ) (hψ : MeasurePreserving ψ volume volume),
      Graphon.pullback W φ hφ = Graphon.pullback (canonicalModel k) ψ hψ := by
  letI := nonempty_of_isProbabilityMeasure μ
  obtain ⟨φ,hφ⟩ := μ.exists_measurePreserving_from_unitInterval
  let d := c ∘ φ
  have hd : Measurable d := hc.comp hφ.measurable
  have hdm (i : Fin k) : volume.real (d ⁻¹' {i})=1/(k:ℝ) := by
    change (volume (φ ⁻¹' (c ⁻¹' {i}))).toReal = _
    rw [hφ.measure_preimage (hc (measurableSet_singleton i)).nullMeasurableSet]
    exact hm i
  obtain ⟨e,he,hmodel⟩ := balanced_relabel (NeZero.pos k) d (canonicalLabel k) hd
    (measurable_canonicalLabel k) hdm (canonicalLabel_mass k)
  refine ⟨φ,e,hφ,he,Eq.trans ?_ hmodel⟩
  apply Graphon.ext
  apply SymmKernel.ext
  apply AEEqFun.ext
  filter_upwards [Graphon.pullback_ae W φ hφ,(hφ.prod hφ).quasiMeasurePreserving.ae hw,
    bundle_ae (μ:=volume) (balancedKernel d) (measurable_balancedKernel hd) (balancedKernel_symm _) (balancedKernel_unit _)]
    with p h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

/-- Proposition (rigidity), forward direction, with the cut infimum taken over
common representations even when the original graphon is on another space. -/
theorem balanced_graphon_values_and_distance [StandardBorelSpace α] {k : ℕ} [NeZero k]
    (W : Graphon α μ) (c : α → Fin k) (hc : Measurable c)
    (hm : ∀ i, μ.real (c ⁻¹' {i})=1/(k:ℝ)) (hw : W.toAEEqFun =ᵐ[μ.prod μ] balancedKernel c) :
    graphonTau W=1/(4*(k:ℝ)) ∧ graphonQ W=1/(16*(k:ℝ)^2) ∧ commonCutDistance W (canonicalModel k)=0 := by
  obtain ⟨ht,hq⟩ := equal_block_values μ (NeZero.pos k) c hc hm
  refine ⟨(tau_congr_kernel hw).trans ht,(q_congr_kernel hw).trans hq,le_antisymm ?_ (commonCutDistance_nonneg ..)⟩
  obtain ⟨φ,ψ,hφ,hψ,h⟩ := balanced_common_representation W c hc hm hw
  apply csInf_le (common_values_bdd W (canonicalModel k))
  exact ⟨φ,ψ,hφ,hψ,by rw [h,Graphon.cutNormDiff_self]⟩

end ClusterAnalysis
