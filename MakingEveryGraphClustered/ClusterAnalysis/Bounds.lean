import ClusterAnalysis.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Set Topology
open scoped BigOperators

noncomputable section
namespace ClusterAnalysis

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem FractionalPartition.le_one (f : FractionalPartition α μ) (i : ℕ) :
    ∀ᵐ x ∂μ, f.f i x ≤ 1 := by
  have hall := (ae_all_iff.mpr f.nonneg)
  filter_upwards [hall, f.sum_le (i+1)] with x hx hsum
  exact (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans hsum

theorem FractionalPartition.integrable [IsProbabilityMeasure μ] (f : FractionalPartition α μ)
    (i : ℕ) : Integrable (f.f i) μ := by
  apply (integrable_const (1 : ℝ)).mono' (f.meas i).aestronglyMeasurable
  filter_upwards [f.nonneg i, f.le_one i] with x h0 h1
  simpa [Real.norm_eq_abs,abs_of_nonneg h0] using h1

theorem FractionalPartition.mass_sum_le [IsProbabilityMeasure μ] (f : FractionalPartition α μ)
    (N : ℕ) : ∑ i ∈ Finset.range N, (∫ x, f.f i x ∂μ) ≤ 1 := by
  rw [← integral_finsetSum _ (fun i _ => f.integrable i)]
  have h := integral_mono_ae (integrable_finsetSum _ (fun i _ => f.integrable i))
      (integrable_const (1 : ℝ)) (f.sum_le N)
  simpa using h

theorem FractionalPartition.summable_mass [IsProbabilityMeasure μ] (f : FractionalPartition α μ) :
    Summable (fun i => ∫ x, f.f i x ∂μ) :=
  summable_of_sum_range_le (fun i => integral_nonneg_of_ae (f.nonneg i)) f.mass_sum_le

theorem FractionalPartition.tsum_mass_le [IsProbabilityMeasure μ] (f : FractionalPartition α μ) :
    (∑' i, ∫ x, f.f i x ∂μ) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun i => integral_nonneg_of_ae (f.nonneg i)) f.mass_sum_le

theorem quad_bound [IsProbabilityMeasure μ] (W : α × α → ℝ)
    (hw : ∀ᵐ p ∂μ.prod μ, W p ∈ Icc (0:ℝ) 1)
    {g : α → ℝ} (hg : Integrable g μ) (h0 : ∀ᵐ x ∂μ, 0 ≤ g x) :
    |quad μ W g| ≤ (∫ x, g x ∂μ)^2 := by
  rw [pow_two, ← integral_prod_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hg.mul_prod hg)
  filter_upwards [hw, Measure.quasiMeasurePreserving_fst.ae h0, Measure.quasiMeasurePreserving_snd.ae h0]
    with p h hx hy
  change 0 ≤ g p.1 at hx
  change 0 ≤ g p.2 at hy
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
  have hb : |1-2*W p| ≤ 1 := abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
  calc
    _ ≤ 1 * g p.1 * g p.2 := by gcongr
    _ = _ := by ring

theorem FractionalPartition.quad_le_mass [IsProbabilityMeasure μ] (f : FractionalPartition α μ)
    (W : α × α → ℝ) (hw : ∀ᵐ p ∂μ.prod μ, W p ∈ Icc (0:ℝ) 1) (i : ℕ) :
    |quad μ W (f.f i)| ≤ ∫ x, f.f i x ∂μ := by
  apply (quad_bound W hw (f.integrable i) (f.nonneg i)).trans
  have h := integral_mono_ae (f.integrable i) (integrable_const (1 : ℝ)) (f.le_one i)
  simp only [integral_const, probReal_univ, one_smul] at h
  have hn := integral_nonneg_of_ae (f.nonneg i)
  nlinarith [mul_nonneg hn (sub_nonneg.mpr h)]

theorem FractionalPartition.summable_quad [IsProbabilityMeasure μ] (f : FractionalPartition α μ)
    (W : α × α → ℝ) (hw : ∀ᵐ p ∂μ.prod μ, W p ∈ Icc (0:ℝ) 1) :
    Summable (fun i => quad μ W (f.f i)) :=
  Summable.of_norm_bounded f.summable_mass fun i => by
    simpa only [Real.norm_eq_abs] using f.quad_le_mass W hw i

theorem cost_range_bddBelow [IsProbabilityMeasure μ] (W : α × α → ℝ)
    (hw : ∀ᵐ p ∂μ.prod μ, W p ∈ Icc (0:ℝ) 1) :
    BddBelow (Set.range (cost μ W)) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨f,rfl⟩
  have hb : (∑' i, -(∫ x, f.f i x ∂μ)) ≤ ∑' i, quad μ W (f.f i) :=
    f.summable_mass.neg.tsum_le_tsum (fun i => (abs_le.mp (f.quad_le_mass W hw i)).1)
        (f.summable_quad W hw)
  rw [tsum_neg] at hb
  have h := integral_nonneg_of_ae (hw.mono fun _ h => h.1)
  unfold cost
  linarith [f.tsum_mass_le]

theorem tau_le_cost [IsProbabilityMeasure μ] (W : α × α → ℝ)
    (hw : ∀ᵐ p ∂μ.prod μ, W p ∈ Icc (0:ℝ) 1) (f : FractionalPartition α μ) :
    tau μ W ≤ cost μ W f :=
  csInf_le (cost_range_bddBelow W hw) (Set.mem_range_self _)

def singleBlock (μ : Measure α) (g : α → ℝ) (hm : Measurable g)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ g x) (h1 : ∀ᵐ x ∂μ, g x ≤ 1) : FractionalPartition α μ where
  f i := if i = 0 then g else 0
  meas i := by split <;> first | exact hm | exact measurable_const
  nonneg i := by split <;> first | exact h0 | simp
  sum_le N := by
    filter_upwards [h1] with x hx
    cases N <;> simp_all [ite_apply]

theorem cost_singleBlock (μ : Measure α) (W : α × α → ℝ) (g : α → ℝ)
    (hm : Measurable g) (h0 : ∀ᵐ x ∂μ, 0 ≤ g x) (h1 : ∀ᵐ x ∂μ, g x ≤ 1) :
    cost μ W (singleBlock μ g hm h0 h1) = (∫ p, W p ∂μ.prod μ)/2 + quad μ W g/2 := by
  unfold cost
  rw [tsum_eq_single 0]
  · simp [singleBlock]
  · intro i hi
    simp [singleBlock,hi,quad]

theorem half_sub_quad_nonneg [IsProbabilityMeasure μ] (W : α × α → ℝ)
    (hw : ∀ᵐ p ∂μ.prod μ, W p ∈ Icc (0:ℝ) 1)
    (ht : tau μ W = (∫ p, W p ∂μ.prod μ)/2)
    (g : α → ℝ) (hm : Measurable g) (h0 : ∀ᵐ x ∂μ, 0 ≤ g x) (h1 : ∀ᵐ x ∂μ, g x ≤ 1) :
    0 ≤ ∫ p, (1/2-W p)*g p.1*g p.2 ∂μ.prod μ := by
  have h := tau_le_cost W hw (singleBlock μ g hm h0 h1)
  rw [ht,cost_singleBlock] at h
  have he : quad μ W g = 2 * ∫ p, (1/2-W p)*g p.1*g p.2 ∂μ.prod μ := by
    rw [← integral_const_mul]
    unfold quad
    congr 1
    funext p
    ring
  linarith

end ClusterAnalysis
