import ClusterAnalysis.Bounds

/-! Pair collision kernels and explicit fractional partitions obtained by
assigning one of two labels independently at each sampled point. The label
`none` means that the point gets a private singleton. -/
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def collision (f : FractionalPartition α μ) (x y : α) : ℝ :=
  ∑' i, f.f i x * f.f i y

theorem cost_collision [IsProbabilityMeasure μ] (W : α × α → ℝ)
    (hm : Measurable W) (hb : ∀ᵐ p ∂μ.prod μ, W p ∈ Icc (0:ℝ) 1) (f : FractionalPartition α μ) :
    cost μ W f = (∫ p, W p ∂μ.prod μ)/2 +
      (∫ p, (1-2*W p)*collision f p.1 p.2 ∂μ.prod μ)/2 := by
  let F (i : ℕ) (p : α × α) := (1 - 2*W p)*f.f i p.1*f.f i p.2
  have hN (i : ℕ) : ∀ᵐ p ∂μ.prod μ, ‖F i p‖ ≤ f.f i p.1 * f.f i p.2 := by
    filter_upwards [hb,Measure.quasiMeasurePreserving_fst.ae (f.nonneg i),
       Measure.quasiMeasurePreserving_snd.ae (f.nonneg i)] with p hw hx hy
    change 0 ≤ f.f i p.1 at hx
    change 0 ≤ f.f i p.2 at hy
    simp only [F, norm_mul, Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hy]
    have hk : |1-2*W p| ≤ 1 := abs_le.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hx hk) hy
  have hI (i : ℕ) : Integrable (F i) (μ.prod μ) :=
    ((f.integrable i).mul_prod (f.integrable i)).mono'
      ((measurable_const.sub (measurable_const.mul hm)).mul ((f.meas i).comp measurable_fst) |>.mul
       ((f.meas i).comp measurable_snd)).aestronglyMeasurable (hN i)
  have hS : Summable (fun i => ∫ p, ‖F i p‖ ∂μ.prod μ) := by
    apply Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _)) _ f.summable_mass
    intro i
    have hu := integral_mono_ae (hI i).norm ((f.integrable i).mul_prod (f.integrable i)) (hN i)
    rw [integral_prod_mul] at hu
    have hn := integral_nonneg_of_ae (f.nonneg i)
    have ho := integral_mono_ae (f.integrable i) (integrable_const (1:ℝ)) (f.le_one i)
    simp only [integral_const,probReal_univ,one_smul] at ho
    exact hu.trans (mul_le_of_le_one_right hn ho)
  unfold cost
  congr 2
  change (∑' i, ∫ p, F i p ∂μ.prod μ) = _
  rw [integral_tsum_of_summable_integral_norm hI hS]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  simp only [F,collision,mul_assoc,tsum_mul_left]

instance : MeasurableSpace (Option ℕ) := ⊤
instance : DiscreteMeasurableSpace (Option ℕ) := ⟨fun _ => trivial⟩

def labelWeight (t : Option ℕ) (i : ℕ) : ℝ := if t = some i then 1 else 0

def sameLabel (s t : Option ℕ) : ℝ := match s with
  | none => 0
  | some i => labelWeight t i

theorem labelWeight_sum (t : Option ℕ) (N : ℕ) :
    (∑ i ∈ Finset.range N, labelWeight t i) ≤ 1 := by
  cases t with
  | none => simp [labelWeight]
  | some i => simp [labelWeight]; split <;> norm_num

theorem hasSum_sameLabel (s t : Option ℕ) :
    HasSum (fun i => labelWeight s i * labelWeight t i) (sameLabel s t) := by
  cases s with
  | none => simp [sameLabel,labelWeight]
  | some i =>
    simp only [sameLabel]
    convert hasSum_ite_eq i (labelWeight t i) using 1
    funext j
    by_cases h : j=i
    · subst j; simp [labelWeight]
    · simp [h, Ne.symm h, labelWeight]

/-- An independent choice between labels a(x), b(x), with probability w(x)
of the second label. -/
def mixPart (μ : Measure α) (a b : α → Option ℕ) (ha : Measurable a) (hb : Measurable b)
    (w : α → ℝ) (hw : Measurable w) (h : ∀ᵐ x ∂μ, w x ∈ Icc (0:ℝ) 1) : FractionalPartition α μ where
  f i x := (1-w x)*labelWeight (a x) i + w x*labelWeight (b x) i
  meas i := by
    have aux (d : α → Option ℕ) (hd : Measurable d) : Measurable (fun x => labelWeight (d x) i) :=
      measurable_const.ite (hd (measurableSet_singleton (some i))) measurable_const
    exact ((measurable_const.sub hw).mul (aux _ ha)).add (hw.mul (aux _ hb))
  nonneg i := by
    filter_upwards [h] with x hx
    have hh (t : Option ℕ) : 0 ≤ labelWeight t i := by unfold labelWeight; split <;> norm_num
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (hh _)) (mul_nonneg hx.1 (hh _))
  sum_le N := by
    filter_upwards [h] with x hx
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h₁ := mul_le_mul_of_nonneg_left (labelWeight_sum (a x) N) (sub_nonneg.mpr hx.2)
    have h₂ := mul_le_mul_of_nonneg_left (labelWeight_sum (b x) N) hx.1
    linarith

def mixCollision (a b c d : Option ℕ) (p q : ℝ) : ℝ :=
  (1-p)*(1-q)*sameLabel a c + (1-p)*q*sameLabel a d +
  p*(1-q)*sameLabel b c + p*q*sameLabel b d

theorem collision_mix (a b : α → Option ℕ) (ha hb) (w : α → ℝ) (hw h) (x y : α) :
    collision (mixPart μ a b ha hb w hw h) x y =
      mixCollision (a x) (b x) (a y) (b y) (w x) (w y) := by
  let p := w x
  let q := w y
  have hh := ((((hasSum_sameLabel (a x) (a y)).mul_left ((1-p)*(1-q))).add
      ((hasSum_sameLabel (a x) (b y)).mul_left ((1-p)*q))).add
      ((hasSum_sameLabel (b x) (a y)).mul_left (p*(1-q)))).add
      ((hasSum_sameLabel (b x) (b y)).mul_left (p*q))
  apply HasSum.tsum_eq
  apply hh.congr_fun
  intro i
  dsimp only [mixPart,p,q]
  ring

end ClusterAnalysis
