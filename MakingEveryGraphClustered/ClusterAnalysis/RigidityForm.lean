import ClusterAnalysis.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
noncomputable section
namespace ClusterAnalysis

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Bounded measurable real test functions. This property is used only to
discharge Fubini and linearity hypotheses. -/
structure BddMeas (f : α → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ C : ℝ, ∀ x, |f x| ≤ C

namespace BddMeas
theorem ofUnit {f : α → ℝ} (hm : Measurable f) (h : ∀ x, f x ∈ Icc 0 1) : BddMeas f :=
  ⟨hm,1,fun x => by rw [abs_of_nonneg (h x).1]; exact (h x).2⟩
theorem const (c : ℝ) : BddMeas (fun _ : α => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩
theorem comp {f : β → ℝ} (hf : BddMeas f) {g : α → β} (hg : Measurable g) : BddMeas (fun x => f (g x)) :=
  ⟨hf.meas.comp hg, by obtain ⟨C,h⟩ := hf.bound; exact ⟨C, fun x => h _⟩⟩
theorem add {f g : α → ℝ} (hf : BddMeas f) (hg : BddMeas g) : BddMeas (fun x => f x + g x) := by
  obtain ⟨C,h⟩ := hf.bound; obtain ⟨D,k⟩ := hg.bound
  exact ⟨hf.meas.add hg.meas, C+D, fun x => (abs_add_le ..).trans (add_le_add (h x) (k x))⟩
theorem sub {f g : α → ℝ} (hf : BddMeas f) (hg : BddMeas g) : BddMeas (fun x => f x - g x) := by
  obtain ⟨C,h⟩ := hf.bound; obtain ⟨D,k⟩ := hg.bound
  exact ⟨hf.meas.sub hg.meas, C+D, fun x => (abs_sub ..).trans (add_le_add (h x) (k x))⟩
theorem mul {f g : α → ℝ} (hf : BddMeas f) (hg : BddMeas g) : BddMeas (fun x => f x * g x) := by
  obtain ⟨C,h⟩ := hf.bound; obtain ⟨D,k⟩ := hg.bound
  exact ⟨hf.meas.mul hg.meas, C*D, fun x => by rw [abs_mul]; exact mul_le_mul (h x) (k x) (abs_nonneg _) ((abs_nonneg _).trans (h x))⟩
theorem integrable {f : α → ℝ} (hf : BddMeas f) (μ : Measure α) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C,h⟩ := hf.bound
  exact Integrable.of_bound hf.meas.aestronglyMeasurable C (.of_forall (fun x => by simpa using h x))
theorem marginal {f : α × β → ℝ} (hf : BddMeas f) (μ : Measure β) [IsProbabilityMeasure μ] :
    BddMeas (fun x => ∫ y, f (x,y) ∂μ) := by
  obtain ⟨C,h⟩ := hf.bound
  refine ⟨hf.meas.stronglyMeasurable.integral_prod_right'.measurable, C, fun x => ?_⟩
  have he := norm_integral_le_of_norm_le_const (μ := μ) (C := C)
    (f := fun y => f (x,y)) (.of_forall (fun y => by simpa using h (x,y)))
  simpa [Real.norm_eq_abs] using he
end BddMeas

variable (μ : Measure α) [IsProbabilityMeasure μ]
variable (W : α × α → ℝ)

def form (f g : α → ℝ) : ℝ := ∫ p, (1/2-W p)*f p.1*g p.2 ∂μ.prod μ

theorem form_test_bdd (hW : BddMeas W) {f g : α → ℝ} (hf : BddMeas f) (hg : BddMeas g) :
    BddMeas (fun p : α × α => (1/2-W p)*f p.1*g p.2) :=
  (((BddMeas.const _).sub hW).mul (hf.comp measurable_fst)).mul (hg.comp measurable_snd)

theorem form_symm (hs : ∀ x y, W (x,y) = W (y,x)) (f g : α → ℝ) :
    form μ W f g = form μ W g f := by
  unfold form
  rw [← integral_prod_swap (fun p : α × α => (1/2-W p)*f p.1*g p.2)]
  apply integral_congr_ae
  exact .of_forall (fun ⟨x,y⟩ => by dsimp; rw [hs y x]; ring)

theorem form_add (hW : BddMeas W) {f g t : α → ℝ} (hf : BddMeas f) (hg : BddMeas g) (ht : BddMeas t) :
    form μ W (fun x => f x+g x) t = form μ W f t + form μ W g t := by
  unfold form
  rw [← integral_add ((form_test_bdd W hW hf ht).integrable _) ((form_test_bdd W hW hg ht).integrable _)]
  exact integral_congr_ae (.of_forall (fun p => by dsimp; ring))

omit [IsProbabilityMeasure μ] in
theorem form_mul (c : ℝ) (f t : α → ℝ) :
    form μ W (fun x => c*f x) t = c*form μ W f t := by
  unfold form
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall (fun p => by dsimp; ring))

omit [IsProbabilityMeasure μ] in
theorem copositive_scaled
    (copos : ∀ g : α → ℝ, Measurable g → (∀ x, g x ∈ Icc 0 1) → 0 ≤ form μ W g g)
    (f : α → ℝ) (hf : BddMeas f) (hn : ∀ x, 0 ≤ f x) : 0 ≤ form μ W f f := by
  obtain ⟨C,hC⟩ := hf.bound
  let s := max C 1
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let g := fun x => s⁻¹*f x
  have hg : ∀ x, g x ∈ Icc 0 1 := by
    intro x
    have hx : f x ≤ s := (le_abs_self _).trans ((hC x).trans (le_max_left _ _))
    exact ⟨mul_nonneg (inv_nonneg.mpr hs.le) (hn x), by dsimp [g]; rw [← div_eq_inv_mul, div_le_one hs]; exact hx⟩
  have h := copos g (measurable_const.mul hf.meas) hg
  have he : form μ W g g = (s⁻¹*s⁻¹)*form μ W f f := by
    unfold form g
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall (fun p => by dsimp; ring))
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (mul_pos (inv_pos.mpr hs) (inv_pos.mpr hs))

theorem first_variation_nonneg (hW : BddMeas W) (hs : ∀ x y, W (x,y) = W (y,x))
    (copos : ∀ g : α → ℝ, Measurable g → (∀ x, g x ∈ Icc 0 1) → 0 ≤ form μ W g g)
    (f g : α → ℝ) (hf : BddMeas f) (hg : BddMeas g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hzero : form μ W f f = 0) :
    0 ≤ form μ W f g := by
  have he (t : ℝ) (ht : 0 ≤ t) : 0 ≤ 2*t*form μ W f g + form μ W g g := by
    let u := fun x => t*f x+g x
    have ht' : BddMeas (fun x => t*f x) := (BddMeas.const _).mul hf
    have hp := copositive_scaled μ W copos u (ht'.add hg)
      (fun x => add_nonneg (mul_nonneg ht (hf0 x)) (hg0 x))
    unfold u at hp
    rw [form_add μ W hW ht' hg (ht'.add hg), form_mul, form_symm μ W hs f, form_symm μ W hs g,
        form_add μ W hW ht' hg hf, form_mul, form_add μ W hW ht' hg hg, form_mul,
        form_symm μ W hs g f, hzero] at hp
    linarith
  by_contra! neg
  let t := (|form μ W g g|+1)/(-form μ W f g)
  have ht : 0 ≤ t := div_nonneg (by positivity) (neg_nonneg.mpr neg.le)
  have hm : t*(-form μ W f g) = |form μ W g g|+1 := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr neg))
  have hb := he t ht
  nlinarith [le_abs_self (form μ W g g)]

end ClusterAnalysis
