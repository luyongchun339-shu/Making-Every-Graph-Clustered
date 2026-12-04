import ClusterAnalysis.RigidityCodegrees
import ClusterAnalysis.RigidityRows

open MeasureTheory Filter Set
noncomputable section
namespace ClusterAnalysis

variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α) [IsProbabilityMeasure μ] (W : α × α → ℝ)

/-- Positive support of the row at x. -/
def rowSupport (x : α) : Set α := {y | 0 < W (x,y)}

theorem measurable_rowSupport (hm : Measurable W) (x : α) : MeasurableSet (rowSupport W x) :=
  measurableSet_lt measurable_const (hm.comp (measurable_const.prodMk measurable_id))

theorem integrated_codegree (hW : BddMeas W) (sym : ∀ x y, W (x,y)=W (y,x)) {d : ℝ}
    (hreg : ∀ᵐ x ∂μ, degree μ W x = d) (x : α) :
    (∫ y, codegree μ W x y ∂μ) = d*degree μ W x := by
  have hf : BddMeas (fun p : α×α => W (x,p.2)*W p) :=
    ((row_bdd W hW x).comp measurable_snd).mul hW
  unfold codegree
  rw [integral_integral_swap (hf.integrable (μ.prod μ)), degree, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hreg] with z hz
  have he : (∫ y, W (y,z) ∂μ) = d := by simpa only [sym _ z,degree] using hz
  rw [integral_const_mul, he, mul_comm]

/-- Stages 2 and 3 for the individual rows. This statement identifies their
measure, values and agreement along every positive edge, almost everywhere. -/
theorem rigidity_rows [MeasurableSpace.CountablyGenerated α]
    (hm : Measurable W) (bound : ∀ p, W p ∈ Icc 0 1)
    (sym : ∀ x y, W (x,y) = W (y,x)) {t : ℝ} (ht : 0<t)
    (dust_opt : tau μ W = (∫ p, W p ∂μ.prod μ)/2)
    (regular : ∀ᵐ x ∂μ, degree μ W x = 2*t) (sharp : q μ W = t^2) :
    ∀ᵐ x ∂μ, μ.real (rowSupport W x) = 4*t ∧
      ((fun y => W (x,y)) =ᵐ[μ] (rowSupport W x).indicator (fun _ => (1/2:ℝ))) ∧
      (∀ᵐ y ∂μ, y ∈ rowSupport W x →
        (fun z => W (y,z)) =ᵐ[μ] (fun z => W (x,z))) := by
  classical
  have hW := BddMeas.ofUnit hm bound
  have hc := rigidity_codegrees μ W hm bound sym dust_opt regular sharp
  have hd := diagonal_codegree_bound μ W hm bound t (hc.mono fun x hx => hx.mono fun y hy => hy.1)
  filter_upwards [hc,hd,regular] with x hcx hdx hreg
  let S := rowSupport W x
  let I := S.indicator (fun _ => (1:ℝ))
  let f := fun z => W (x,z)
  have hs : MeasurableSet S := measurable_rowSupport W hm x
  have hi : BddMeas I := BddMeas.ofUnit (measurable_const.indicator hs) (fun y => by
    by_cases h : y ∈ S <;> simp [I,h])
  have hf := row_bdd W hW x
  have hvol : (∫ z, I z ∂μ) = μ.real S := integral_indicator_one hs
  have hbound : μ.real S ≤ 4*t := by
    have hp : (fun y => t * I y) ≤ᵐ[μ] codegree μ W x := by
      filter_upwards [hcx] with y hy
      by_cases h : y ∈ S
      · simp [I,h,hy.2 h]
      · simpa [I,h,codegree] using (integral_nonneg (μ := μ) (fun z => mul_nonneg (bound (x,z)).1 (bound (y,z)).1))
    have ineq := integral_mono_ae (((BddMeas.const t).mul hi).integrable μ) ((codegree_bdd μ W hW x).integrable μ) hp
    rw [integral_const_mul,hvol,integrated_codegree μ W hW sym regular,hreg] at ineq
    nlinarith
  have ha : (fun y => 2*f y-I y) =ᵐ[μ] 0 := by
    let F := fun y => 2*f y-I y
    have hF : BddMeas F := ((BddMeas.const 2).mul hf).sub hi
    have hsq : (∫ y, F y * F y ∂μ) =
        4*(∫ y, f y * f y ∂μ) - 4*(∫ y, f y ∂μ) + μ.real S := by
      have hiSub := (((BddMeas.const 4).mul (hf.mul hf)).sub ((BddMeas.const 4).mul hf)).integrable μ
      rw [← hvol, ← integral_const_mul,← integral_const_mul,
        ← integral_sub (((hf.mul hf).integrable μ).const_mul 4) ((hf.integrable μ).const_mul 4),
        ← integral_add hiSub (hi.integrable μ)]
      apply integral_congr_ae
      refine .of_forall fun y => ?_
      by_cases h : y ∈ S
      · simp [F,I,h]; ring
      · have hz : f y = 0 := by
          change ¬0 < W (x,y) at h
          exact le_antisymm (le_of_not_gt h) (bound _).1
        simp [F,I,h,hz]
        change W (x,y) = 0 at hz
        simp [hz]
    have hg : (∫ y, f y ∂μ) = 2*t := hreg
    have hn : (∫ y, f y*f y ∂μ) ≤ t := by simpa only [f,pow_two] using hdx
    have hev : (∫ y, F y*F y ∂μ) = 0 :=
      le_antisymm (by linarith) (integral_nonneg fun _ => mul_self_nonneg _)
    have hz := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun y => mul_self_nonneg (F y))
      ((hF.mul hF).integrable μ)).mp hev
    filter_upwards [hz] with y hy
    exact mul_self_eq_zero.mp hy
  have heq : (fun z => 2*f z) =ᵐ[μ] I := ha.mono (fun y hy => sub_eq_zero.mp hy)
  have hsize : μ.real S = 4*t := by
    have h := integral_congr_ae heq
    rw [integral_const_mul, hvol] at h
    change 2*degree μ W x = _ at h
    rw [hreg] at h
    linarith
  refine ⟨hsize, ?_, ?_⟩
  · filter_upwards [heq] with y hy
    by_cases h : y ∈ S
    · simp only [I, indicator_of_mem h] at hy
      change f y = S.indicator _ y
      rw [indicator_of_mem h]
      linarith
    · simp only [I, indicator_of_notMem h] at hy
      change f y = S.indicator _ y
      rw [indicator_of_notMem h]
      linarith
  · filter_upwards [hcx,hd] with y hy hdy
    intro hpos
    have hcxy := hy.2 hpos
    let g := fun z => W (y,z)
    have hg := row_bdd W hW y
    have hf' : BddMeas f := hf
    have hg' : BddMeas g := hg
    let F := fun z => f z-g z
    have hF : BddMeas F := hf'.sub hg'
    have hsq : (∫ z, F z*F z ∂μ) =
        (∫ z, f z*f z ∂μ) + (∫ z, g z*g z ∂μ) - 2*codegree μ W x y := by
      unfold codegree
      rw [← integral_const_mul,← integral_add ((hf'.mul hf').integrable μ) ((hg'.mul hg').integrable μ),
        ← integral_sub (((hf'.mul hf').add (hg'.mul hg')).integrable μ) (((hf'.mul hg').integrable μ).const_mul 2)]
      apply integral_congr_ae
      exact .of_forall (fun z => by dsimp [F,f,g]; ring)
    have hx : (∫ z, f z*f z ∂μ) ≤ t := by simpa only [pow_two] using hdx
    have hy' : (∫ z, g z*g z ∂μ) ≤ t := by simpa only [pow_two] using hdy
    have hev : (∫ z, F z*F z ∂μ) = 0 :=
      le_antisymm (by linarith) (integral_nonneg fun _ => mul_self_nonneg _)
    have hz := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun z => mul_self_nonneg (F z))
      ((hF.mul hF).integrable μ)).mp hev
    filter_upwards [hz] with z hzz
    exact (sub_eq_zero.mp (mul_self_eq_zero.mp hzz)).symm

end ClusterAnalysis
