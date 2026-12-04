import ClusterAnalysis.RigiditySupport

open MeasureTheory Filter Set
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α) [IsProbabilityMeasure μ] (W : α × α → ℝ)

/-- The measurable equivalence class of the row at x. -/
def rowClass (x : α) : Set α := {y | (fun z => W (y,z)) =ᵐ[μ] (fun z => W (x,z))}

theorem measurable_rowClass (hW : BddMeas W) (x : α) : MeasurableSet (rowClass μ W x) := by
  let f := fun p : α×α => W p - W (x,p.2)
  have hf : BddMeas f := hW.sub ((row_bdd W hW x).comp measurable_snd)
  have hh := ((hf.mul hf).marginal μ).meas
  have he : rowClass μ W x = {y | (∫ z, f (y,z)*f (y,z) ∂μ) = 0} := by
    ext y
    have hsq := (integral_eq_zero_iff_of_nonneg_ae (.of_forall (fun z => mul_self_nonneg (f (y,z))))
      (((hf.mul hf).comp (measurable_const.prodMk measurable_id)).integrable μ))
    constructor
    · intro hy
      apply hsq.mpr
      filter_upwards [hy] with z hz
      change (W (y,z)-W (x,z))*(W (y,z)-W (x,z)) = 0
      simp [hz]
    · intro hy
      have hh := hsq.mp hy
      filter_upwards [hh] with z hz
      exact sub_eq_zero.mp (mul_self_eq_zero.mp hz)
  rw [he]
  exact measurableSet_eq_fun hh measurable_const

/-- If a positive row support consists a.e. of copies of its own row, the
support is a.e. the entire row class. Symmetry supplies the reverse inclusion. -/
theorem support_eq_class (hW : BddMeas W) (sym : ∀ x y, W (x,y) = W (y,x))
    (x : α) (hpos : μ.real (rowSupport W x) > 0)
    (hform : (fun y => W (x,y)) =ᵐ[μ] (rowSupport W x).indicator (fun _ => (1/2:ℝ)))
    (hmem : ∀ᵐ y ∂μ, y ∈ rowSupport W x → y ∈ rowClass μ W x) :
    rowSupport W x =ᵐ[μ] rowClass μ W x := by
  classical
  let S := rowSupport W x
  let A := rowClass μ W x
  have hA := measurable_rowClass μ W hW x
  have hs : MeasurableSet {p : α×α | p.1 ∈ A → W p = W (x,p.2)} :=
    (hA.preimage measurable_fst).imp (measurableSet_eq_fun hW.meas ((row_bdd W hW x).meas.comp measurable_snd))
  have hrow : ∀ᵐ y ∂μ, ∀ᵐ z ∂μ, y ∈ A → W (y,z) = W (x,z) := by
    apply Filter.Eventually.of_forall
    intro y
    by_cases hy : y ∈ A
    · change (fun z => W (y,z)) =ᵐ[μ] (fun z => W (x,z)) at hy
      exact hy.mono (fun z hz _ => hz)
    · exact .of_forall fun z hh => False.elim (hy hh)
  have hcol := (Measure.ae_ae_comm hs).mp hrow
  have hμ : μ S ≠ 0 := by
    intro hz
    change (μ S).toReal > 0 at hpos
    simp [hz] at hpos
  obtain ⟨z, hz, ⟨hzy, hzclass⟩, hzform⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμ
    (ae_restrict_of_ae ((hcol.and hmem).and hform))
  change z ∈ rowSupport W x at hz
  have he : W (x,z) = 1/2 := by simpa only [indicator_of_mem hz] using hzform
  have hzx : (fun y => W (z,y)) =ᵐ[μ] (fun y => W (x,y)) := hzclass hz
  filter_upwards [hmem,hzy,hzx] with y h₁ h₂ h₃
  apply propext
  refine ⟨h₁, fun hy => ?_⟩
  have h := h₂ hy
  rw [sym y z, h₃, he] at h
  change 0 < W (x,y)
  linarith

omit [IsProbabilityMeasure μ] in
theorem rowClass_eq_of_common {a b x : α} (ha : x ∈ rowClass μ W a) (hb : x ∈ rowClass μ W b) :
    rowClass μ W a = rowClass μ W b := by
  ext y
  unfold rowClass at *
  simp only [mem_setOf_eq] at *
  have h := ha.symm.trans hb
  exact ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

end ClusterAnalysis
