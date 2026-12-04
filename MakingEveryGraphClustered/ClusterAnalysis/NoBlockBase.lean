import ClusterAnalysis.PurifyDegrees

open MeasureTheory Filter Set
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- Every nondust fiber induces a clique up to a product-null set. -/
def cliqueFibers (μ : Measure α) (W : α × α → ℝ) (b : α → Option ℕ) : Prop :=
  ∀ i, ∀ᵐ p ∂μ.prod μ, b p.1 = some i → b p.2 = some i → W p = 1

def fiberMass (μ : Measure α) (b : α → Option ℕ) (i : ℕ) : ℝ :=
  ∫ y, labelWeight (b y) i ∂μ

def fiberDegree (μ : Measure α) (W : α × α → ℝ) (b : α → Option ℕ) (i : ℕ) (x : α) : ℝ :=
  ∫ y, W (x,y) * labelWeight (b y) i ∂μ

theorem labelWeight_bmeas (b : α → Option ℕ) (hb : Measurable b) (i : ℕ) :
    BMeas (fun x => labelWeight (b x) i) :=
  BMeas.same (measurable_const (a := some i)) hb

theorem measurable_fiberDegree (W : α × α → ℝ) (hm : Measurable W)
    (b : α → Option ℕ) (hb : Measurable b) (i : ℕ) : Measurable (fiberDegree μ W b i) :=
  (hm.mul ((labelWeight_bmeas b hb i).meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem hardDegree_at_label (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
    (b : α → Option ℕ) (hb : Measurable b) {x : α} {i : ℕ} (hx : b x = some i) :
    hardDegree μ W b x = degree μ W x + fiberMass μ b i - 2*fiberDegree μ W b i x := by
  let F := fun y : α => W (x,y)
  let G := fun y : α => labelWeight (b y) i
  have hf : BMeas F := (BMeas.kernel hm hw).slice x
  have hg : BMeas G := labelWeight_bmeas b hb i
  change (∫ y, errorAt (b x) (b y) (W (x,y)) ∂μ) = _
  have h (y : α) : errorAt (b x) (b y) (W (x,y)) = F y + G y - 2*(F y*G y) := by
    simp only [hx,errorAt,sameLabel,F,G]; ring
  simp only [h, integral_sub ((hf.add hg).int _) (((hf.mul hg).int _).const_mul 2),
    integral_add (hf.int _) (hg.int _), integral_const_mul]
  rfl

theorem fiberDegree_full_iff (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
    (b : α → Option ℕ) (hb : Measurable b) (i : ℕ) (x : α) :
    fiberDegree μ W b i x = fiberMass μ b i ↔ ∀ᵐ y ∂μ, b y = some i → W (x,y) = 1 := by
  let F := fun y : α => W (x,y)
  let G := fun y : α => labelWeight (b y) i
  have hf : BMeas F := (BMeas.kernel hm hw).slice x
  have hg : BMeas G := labelWeight_bmeas b hb i
  have hnn (y : α) : 0 ≤ G y - F y * G y := by
    by_cases hy : b y=some i <;> simp [F,G,labelWeight,hy,(hw (x,y)).2]
  have hh := integral_eq_zero_iff_of_nonneg_ae (μ := μ) (Eventually.of_forall hnn)
    ((hg.sub (hf.mul hg)).int μ)
  rw [integral_sub (hg.int _) ((hf.mul hg).int _)] at hh
  constructor
  · intro he
    change (∫ y, F y*G y ∂μ) = ∫ y, G y ∂μ at he
    have hz := hh.mp (sub_eq_zero.mpr he.symm)
    filter_upwards [hz] with y hy hby
    simp [G,F,labelWeight,hby] at hy
    linarith
  · intro he
    have hz : (fun y => G y - F y*G y) =ᵐ[μ] 0 := by
      filter_upwards [he] with y hy
      by_cases hby : b y = some i <;> simp [F,G,labelWeight,hby,hy]
    exact (sub_eq_zero.mp (hh.mpr hz)).symm

end ClusterAnalysis
