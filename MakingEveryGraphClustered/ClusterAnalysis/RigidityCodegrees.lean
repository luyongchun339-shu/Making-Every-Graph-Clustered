import ClusterAnalysis.RigidityForm
import ClusterAnalysis.Bounds

open MeasureTheory Filter Set
noncomputable section
namespace ClusterAnalysis

variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α) [IsProbabilityMeasure μ] (W : α × α → ℝ)

theorem row_bdd (hW : BddMeas W) (x : α) : BddMeas (fun y => W (x,y)) :=
  hW.comp (measurable_const.prodMk measurable_id)

theorem codegree_bdd (hW : BddMeas W) (x : α) : BddMeas (codegree μ W x) :=
  (((row_bdd W hW x).comp measurable_snd).mul hW).marginal μ

/-- Centered-path integral with its central point fixed. -/
def pathRow (x : α) := ∫ y, ∫ z, W (x,y)*W (x,z)*(1-W (y,z)) ∂μ ∂μ

theorem pathRow_bdd (hW : BddMeas W) : BddMeas (pathRow μ W) := by
  let A : BddMeas (fun p : (α × α) × α => W (p.1.1,p.1.2)) := hW.comp measurable_fst
  let B : BddMeas (fun p : (α × α) × α => W (p.1.1,p.2)) := hW.comp (by fun_prop)
  let C : BddMeas (fun p : (α × α) × α => W (p.1.2,p.2)) := hW.comp (by fun_prop)
  exact (((A.mul B).mul ((BddMeas.const 1).sub C)).marginal μ).marginal μ

/-- The integral of a squared row in the quadratic form equals the
centered path contribution minus half the square of its degree. -/
theorem form_row_identity (hW : BddMeas W) (x : α) :
    form μ W (fun y => W (x,y)) (fun y => W (x,y)) =
    pathRow μ W x - (degree μ W x)^2/2 := by
  let f := fun y => W (x,y)
  have hf := row_bdd W hW x
  let P := fun p : α × α => f p.1*f p.2*(1-W p)
  let E := fun p : α × α => f p.1*f p.2
  have hE : BddMeas E := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  have hP : BddMeas P := hE.mul ((BddMeas.const 1).sub hW)
  have he : (∫ p, E p ∂μ.prod μ) = degree μ W x * degree μ W x := integral_prod_mul f f
  have hp : (∫ p, P p ∂μ.prod μ) = pathRow μ W x := integral_prod P (hP.integrable _)
  rw [← hp,pow_two,← he,div_eq_mul_inv,mul_comm (∫ _, _ ∂_)]
  rw [← integral_const_mul, ← integral_sub (hP.integrable _) ((hE.integrable _).const_mul _)]
  apply integral_congr_ae
  exact .of_forall (fun p => by dsimp [P,E,f]; ring)

/-- Pair a kernel row with any bounded measurable function. Fubini and
symmetry reduce the form to the degree and the codegree. -/
theorem form_row_test (hW : BddMeas W) (sym : ∀ x y, W (x,y)=W (y,x))
    (x : α) (g : α→ℝ) (hg : BddMeas g) :
    form μ W (fun z => W (x,z)) g =
      ∫ y, g y*(degree μ W x/2-codegree μ W x y) ∂μ := by
  have hf := row_bdd W hW x
  rw [form, integral_prod_symm _ ((form_test_bdd W hW hf hg).integrable _)]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  unfold degree codegree
  dsimp only
  rw [show (∫ z, W (x,z) ∂μ)/2 = (1/2)*(∫ z, W (x,z) ∂μ) by ring, ← integral_const_mul]
  rw [← integral_sub ((hf.integrable _).const_mul _) ((hf.mul (row_bdd W hW y)).integrable _)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall (fun z => by dsimp; rw [sym z y]; ring)

/-- Stage 1 of the graphon rigidity proposition. -/
theorem rigidity_codegrees (hm : Measurable W) (bound : ∀ p, W p ∈ Icc 0 1)
    (sym : ∀ x y, W (x,y) = W (y,x)) {t : ℝ}
    (dust_opt : tau μ W = (∫ p, W p ∂μ.prod μ)/2)
    (regular : ∀ᵐ x ∂μ, degree μ W x = 2*t) (sharp : q μ W = t^2) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, codegree μ W x y ≤ t ∧
      (0 < W (x,y) → codegree μ W x y = t) := by
  classical
  have hW := BddMeas.ofUnit hm bound
  have copos : ∀ g : α → ℝ, Measurable g → (∀ x, g x ∈ Icc 0 1) → 0 ≤ form μ W g g := by
    intro g hg hgu
    exact half_sub_quad_nonneg W (.of_forall bound) dust_opt g hg
      (.of_forall fun x => (hgu x).1) (.of_forall fun x => (hgu x).2)
  let F := fun x => form μ W (fun y => W (x,y)) (fun y => W (x,y))
  have hnon (x : α) : 0 ≤ F x := copos _ (row_bdd W hW x).meas (fun _ => bound _)
  have hid : F =ᵐ[μ] (fun x => pathRow μ W x - (2*t)^2/2) := by
    filter_upwards [regular] with x hx
    simp only [F, form_row_identity μ W hW, hx]
  have hiP := (pathRow_bdd μ W hW).integrable μ
  have hzero : F =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae (.of_forall hnon)
      ((hiP.sub (integrable_const _)).congr hid.symm)).mp
    rw [integral_congr_ae hid, integral_sub hiP (integrable_const _),integral_const]
    have he : (∫ x, pathRow μ W x ∂μ)/2 = t^2 := sharp
    simp only [probReal_univ,one_smul]
    linarith
  filter_upwards [hzero,regular] with x hz hreg
  let f := fun z => W (x,z)
  let u := fun y => t - codegree μ W x y
  have hu : BddMeas u := (BddMeas.const _).sub (codegree_bdd μ W hW x)
  have hr : ∀ g : α → ℝ, BddMeas g → (∀ y, 0 ≤ g y) → 0 ≤ ∫ y, g y*u y ∂μ := by
    intro g hg hgn
    have hv := first_variation_nonneg μ W hW sym copos f g (row_bdd W hW x) hg
      (fun z => (bound (x,z)).1) hgn hz
    rw [form_row_test μ W hW sym x g hg, hreg, mul_div_cancel_left₀ t (by norm_num : (2:ℝ) ≠ 0)] at hv
    exact hv
  have hnonU : 0 ≤ᵐ[μ] u := by
    apply ae_nonneg_of_forall_setIntegral_nonneg (hu.integrable _)
    intro S hS _
    let g := S.indicator (fun _ => (1:ℝ))
    have hg : BddMeas g := BddMeas.ofUnit (measurable_const.indicator hS) (fun y => by
      by_cases h : y ∈ S <;> simp [g,Set.indicator_of_mem,Set.indicator_of_notMem,h])
    have hv := hr g hg (fun y => by by_cases h : y ∈ S <;> simp [g,h])
    rw [← integral_indicator hS]
    convert hv using 2
    funext y
    by_cases h : y ∈ S <;> simp [g,h]
  have hFu : (∫ y, f y*u y ∂μ) = 0 := by
    have h := form_row_test μ W hW sym x f (row_bdd W hW x)
    change form μ W f f = 0 at hz
    rw [hz, hreg, mul_div_cancel_left₀ t (by norm_num : (2:ℝ) ≠ 0)] at h
    exact h.symm
  have hprod : (fun y => f y*u y) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hnonU.mono (fun y hy => mul_nonneg (bound _).1 hy))
      (((row_bdd W hW x).mul hu).integrable μ)).mp hFu
  filter_upwards [hnonU,hprod] with y hy hp
  change 0 ≤ t-codegree μ W x y at hy
  change W (x,y)*(t-codegree μ W x y)=0 at hp
  exact ⟨by linarith, fun h => by rcases mul_eq_zero.mp hp with h₀ | h₀ <;> linarith⟩

end ClusterAnalysis
