import ClusterAnalysis.Bounds
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

open MeasureTheory Filter Set Topology
open scoped ENNReal BigOperators
noncomputable section
namespace ClusterAnalysis
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {φ : β → α} (hφ : MeasurePreserving φ ν μ)

private theorem mp_integral {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    {a : Measure γ} {b : Measure δ} {p : γ → δ} (hp : MeasurePreserving p a b)
    {u : δ → ℝ} (hu : Measurable u) :
    (∫ x, u (p x) ∂a) = ∫ x, u x ∂b := by
  conv_rhs => rw [← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable hu.aestronglyMeasurable).symm

include hφ in
private theorem pairMP : MeasurePreserving (Prod.map φ φ) (ν.prod ν) (μ.prod μ) :=
  ⟨hφ.measurable.prodMap hφ.measurable,by
    rw [← Measure.map_prod_map _ _ hφ.measurable hφ.measurable,hφ.map_eq]⟩

def FractionalPartition.pull (f : FractionalPartition α μ) : FractionalPartition β ν where
  f i := f.f i ∘ φ
  meas i := (f.meas i).comp hφ.measurable
  nonneg i := hφ.quasiMeasurePreserving.ae (f.nonneg i)
  sum_le N := hφ.quasiMeasurePreserving.ae (f.sum_le N)

theorem cost_pull (W : α × α → ℝ) (hm : Measurable W) (f : FractionalPartition α μ) :
    cost ν (W ∘ Prod.map φ φ) (f.pull hφ) = cost μ W f := by
  unfold cost
  rw [show (∫ p, (W ∘ Prod.map φ φ) p ∂ν.prod ν) = _ from mp_integral (pairMP hφ) hm]
  congr 2
  apply tsum_congr
  intro i
  apply mp_integral (pairMP hφ) (u := fun p => (1-2*W p)*f.f i p.1*f.f i p.2)
  have hfi := f.meas i
  fun_prop

private def massMeasure (ν : Measure β) (g : β → ℝ) : Measure β :=
  ν.withDensity (fun x => ENNReal.ofReal (g x))

private lemma massMeasure_le {g : β → ℝ} (hg : ∀ᵐ x ∂ν, g x ≤ 1) :
    massMeasure ν g ≤ ν := by
  have h : (fun x => ENNReal.ofReal (g x)) ≤ᵐ[ν] (fun _ => (1 : ℝ≥0∞)) :=
    hg.mono fun x hx => by simpa using ENNReal.ofReal_le_ofReal hx
  simpa [massMeasure] using withDensity_mono h

private def transported (φ : β → α) (f : FractionalPartition β ν) (i : ℕ) :=
  (massMeasure ν (f.f i)).map φ

include hφ in
private lemma transported_le (f : FractionalPartition β ν) (i : ℕ) : transported φ f i ≤ μ := by
  rw [← hφ.map_eq]
  exact Measure.map_mono (massMeasure_le (f.le_one i)) hφ.measurable

private def marginal (μ : Measure α) (φ : β → α) (f : FractionalPartition β ν) (i : ℕ) (x : α) :=
  ((transported φ f i).rnDeriv μ x).toReal

include hφ in
private lemma marginal_int (f : FractionalPartition β ν) (i : ℕ) :
    Integrable (marginal μ φ f i) μ := by
  have hb := transported_le hφ f i
  letI : IsFiniteMeasure (transported φ f i) := ⟨(hb univ).trans_lt (measure_lt_top μ _)⟩
  apply (integrable_const (1:ℝ)).mono' (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable
  filter_upwards [Measure.rnDeriv_le_one_of_le hb] with x hx
  simpa [marginal,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg] using
    ENNReal.toReal_mono ENNReal.one_ne_top hx

include hφ in
private lemma marginal_setIntegral (f : FractionalPartition β ν) (i : ℕ) {s : Set α}
    (hs : MeasurableSet s) :
    (∫ x in s, marginal μ φ f i x ∂μ) = ∫ x in φ ⁻¹' s, f.f i x ∂ν := by
  have hb := transported_le hφ f i
  letI : IsFiniteMeasure (transported φ f i) := ⟨(hb univ).trans_lt (measure_lt_top μ _)⟩
  rw [show (∫ x in s, marginal μ φ f i x ∂μ) = (transported φ f i).real s from
    Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le hb) s]
  rw [measureReal_def,transported,Measure.map_apply hφ.measurable hs,massMeasure,
    withDensity_apply _ (hφ.measurable hs)]
  symm
  exact integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae (f.nonneg i))
    (f.meas i).aestronglyMeasurable

def FractionalPartition.push (hφ : MeasurePreserving φ ν μ) (f : FractionalPartition β ν) : FractionalPartition α μ where
  f := marginal μ φ f
  meas i := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  nonneg _ := .of_forall fun _ => ENNReal.toReal_nonneg
  sum_le N := by
    apply ae_le_of_forall_setIntegral_le (integrable_finsetSum _ (fun i _ => marginal_int hφ f i))
        (integrable_const (1:ℝ))
    intro s hs _
    rw [integral_finsetSum _ (fun i _ => (marginal_int hφ f i).integrableOn)]
    simp_rw [marginal_setIntegral hφ f _ hs]
    rw [← integral_finsetSum _ (fun i _ => (f.integrable i).integrableOn)]
    have h := integral_mono_ae (integrable_finsetSum _ (fun i _ => (f.integrable i).integrableOn
        (s := φ ⁻¹' s))) (integrable_const (1:ℝ)) (ae_restrict_of_ae (f.sum_le N))
    simpa [setIntegral_const,measureReal_def,hφ.measure_preimage hs.nullMeasurableSet] using h

theorem FractionalPartition.setIntegral_push (f : FractionalPartition β ν) (i : ℕ)
    {s : Set α} (hs : MeasurableSet s) :
    (∫ x in s, (f.push hφ).f i x ∂μ) = ∫ x in φ ⁻¹' s, f.f i x ∂ν :=
  marginal_setIntegral hφ f i hs

theorem cost_congr_parts (W : α × α → ℝ) (f g : FractionalPartition α μ)
    (h : ∀ i, f.f i =ᵐ[μ] g.f i) : cost μ W f = cost μ W g := by
  unfold cost
  congr 2
  apply tsum_congr
  intro i
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h i),
    Measure.quasiMeasurePreserving_snd.ae (h i)] with p hx hy
  change f.f i p.1 = g.f i p.1 at hx
  change f.f i p.2 = g.f i p.2 at hy
  simp only [hx,hy]

private lemma weighted_prod {γ : Type*} [MeasurableSpace γ] (a : Measure γ) [IsProbabilityMeasure a]
    (r : γ → ℝ≥0∞) (hr : Measurable r) (ht : ∀ᵐ x ∂a, r x < ⊤)
    (K : γ × γ → ℝ) :
    (∫ p, K p ∂(a.withDensity r).prod (a.withDensity r)) =
    ∫ p, K p * (r p.1).toReal * (r p.2).toReal ∂a.prod a := by
  rw [prod_withDensity hr hr, integral_withDensity_eq_integral_toReal_smul
    (f := fun p : γ × γ => r p.1 * r p.2) ((hr.comp measurable_fst).mul (hr.comp measurable_snd)) _ K]
  · congr 1
    funext p
    rw [ENNReal.toReal_mul,smul_eq_mul]
    ring
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht, Measure.quasiMeasurePreserving_snd.ae ht]
      with p hx hy using ENNReal.mul_lt_top hx hy

theorem cost_push (W : α × α → ℝ) (hm : Measurable W) (f : FractionalPartition β ν) :
    cost μ W (f.push hφ) = cost ν (W ∘ Prod.map φ φ) f := by
  unfold cost
  rw [show (∫ p, (W ∘ Prod.map φ φ) p ∂ν.prod ν) = _ from mp_integral (pairMP hφ) hm]
  congr 2
  apply tsum_congr
  intro i
  let a := massMeasure ν (f.f i)
  let b := transported φ f i
  have ha : a ≤ ν := massMeasure_le (f.le_one i)
  have hb : b ≤ μ := transported_le hφ f i
  letI : IsFiniteMeasure a := ⟨(ha univ).trans_lt (measure_lt_top ν _)⟩
  letI : IsFiniteMeasure b := ⟨(hb univ).trans_lt (measure_lt_top μ _)⟩
  let K (p : α × α) := 1-2*W p
  have hK : Measurable K := by dsimp [K]; fun_prop
  have hmap : MeasurePreserving (Prod.map φ φ) (a.prod a) (b.prod b) :=
    ⟨hφ.measurable.prodMap hφ.measurable,(Measure.map_prod_map a a hφ.measurable hφ.measurable).symm⟩
  calc
    _ = ∫ p, K p ∂b.prod b := by
      have hh := weighted_prod μ (b.rnDeriv μ) (Measure.measurable_rnDeriv _ _)
        (Measure.rnDeriv_lt_top b μ) K
      rw [Measure.withDensity_rnDeriv_eq b μ (Measure.absolutelyContinuous_of_le hb)] at hh
      exact hh.symm
    _ = ∫ p, K (Prod.map φ φ p) ∂a.prod a := (mp_integral hmap hK).symm
    _ = _ := by
      rw [show a = ν.withDensity (fun x => ENNReal.ofReal (f.f i x)) from rfl,
        weighted_prod ν _ (f.meas i).ennreal_ofReal (by simp)]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (f.nonneg i),
          Measure.quasiMeasurePreserving_snd.ae (f.nonneg i)] with p hx hy
      simp only [ENNReal.toReal_ofReal hx,ENNReal.toReal_ofReal hy]
      rfl

include hφ in
/-- The complete set of achievable costs is preserved, and therefore so is its infimum. -/
theorem tau_pullback (W : α × α → ℝ) (hm : Measurable W) :
    tau ν (W ∘ Prod.map φ φ) = tau μ W := by
  unfold tau
  congr 1
  ext c
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨f.push hφ,cost_push hφ W hm f⟩
  · rintro ⟨f,rfl⟩
    exact ⟨f.pull hφ,cost_pull hφ W hm f⟩

include hφ in
theorem q_pullback (W : α × α → ℝ) (hm : Measurable W) :
    q ν (W ∘ Prod.map φ φ) = q μ W := by
  let F (a : α) (b : α) (c : α) := W (a,b)*W (a,c)*(1-W (b,c))
  have h₁ (a b : α) : Measurable (F a b) := by dsimp [F]; fun_prop
  have h₂ (a : α) : Measurable (fun b => ∫ c, F a b c ∂μ) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right' (f := fun p : α × α => F a p.1 p.2)
    apply Measurable.stronglyMeasurable
    dsimp [F]; fun_prop
  have h₃ : Measurable (fun a => ∫ b, ∫ c, F a b c ∂μ ∂μ) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right' (f := fun p : α × α => ∫ c, F p.1 p.2 c ∂μ)
    apply StronglyMeasurable.integral_prod_right' (f := fun p : (α × α) × α => F p.1.1 p.1.2 p.2)
    apply Measurable.stronglyMeasurable
    dsimp [F]; fun_prop
  change (∫ x, ∫ y, ∫ z, F (φ x) (φ y) (φ z) ∂ν ∂ν ∂ν)/2 = _
  simp_rw [mp_integral hφ (h₁ _ _),mp_integral hφ (h₂ _),mp_integral hφ h₃]
  rfl

end ClusterAnalysis
