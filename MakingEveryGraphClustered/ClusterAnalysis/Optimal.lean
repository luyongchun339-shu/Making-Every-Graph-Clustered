import ClusterAnalysis.OptimalLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weak sequential continuity of the graphon quadratic form, including a
direct proof using bounded kernel sections and dominated convergence. -/
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section

namespace ClusterAnalysis

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

private theorem integ_bounded {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsFiniteMeasure ν]
    (g : β → ℝ) (hm : Measurable g) (c : ℝ) (hb : ∀ᵐ x ∂ν, ‖g x‖ ≤ c) : Integrable g ν :=
  memLp_one_iff_integrable.mp (MemLp.of_bound hm.aestronglyMeasurable c hb)

private def applyK (μ : Measure α) (K : α × α → ℝ) (g : α → ℝ) (x : α) : ℝ :=
  ∫ y, g y*K (x,y) ∂μ

private theorem applyK_meas {K : α × α → ℝ} (hK : Measurable K) {g : α → ℝ} (hg : Measurable g) :
    Measurable (applyK μ K g) :=
  ((hg.comp measurable_snd).mul hK).stronglyMeasurable.integral_prod_right'.measurable

private theorem applyK_bound {K : α × α → ℝ} (hK : ∀ᵐ p ∂μ.prod μ, ‖K p‖ ≤ 1)
    {g : α → ℝ} (hg : ∀ᵐ y ∂μ, ‖g y‖ ≤ 1) : ∀ᵐ x ∂μ, ‖applyK μ K g x‖ ≤ 1 := by
  filter_upwards [Measure.ae_ae_of_ae_prod hK] with x hx
  have h : ∀ᵐ y ∂μ, ‖g y*K (x,y)‖ ≤ 1 := by
    filter_upwards [hg,hx] with y hy hp
    rw [norm_mul]
    exact mul_le_one₀ hy (norm_nonneg _) hp
  simpa [applyK] using norm_integral_le_of_norm_le_const h

private theorem kernel_quadratic {K : α × α → ℝ} (hm : Measurable K)
    (hK : ∀ᵐ p ∂μ.prod μ, ‖K p‖ ≤ 1) {g : α → ℝ} (hg : Measurable g)
    (hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1) :
    (∫ p, K p*g p.1*g p.2 ∂μ.prod μ) = ∫ x, g x*applyK μ K g x ∂μ := by
  have h₁ := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ) |>.ae hb
  have h₂ := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ) |>.ae hb
  have hi : Integrable (fun p : α × α => K p*g p.1*g p.2) (μ.prod μ) := by
    apply integ_bounded _ ((hm.mul (hg.comp measurable_fst)).mul (hg.comp measurable_snd)) 1
    filter_upwards [hK,h₁,h₂] with p hk h₁ h₂
    change ‖K p*g p.1*g p.2‖ ≤ 1
    simp only [norm_mul]
    exact mul_le_one₀ (mul_le_one₀ hk (norm_nonneg _) h₁) (norm_nonneg _) h₂
  rw [integral_prod _ hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change (∫ y, K (x,y) * g x * g y ∂μ) = g x * ∫ y, g y * K (x,y) ∂μ
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by ring

/-- Weak convergence of uniformly bounded coordinates suffices for
convergence of the quadratic form of any bounded measurable graphon. -/
theorem quad_weak_tendsto (W : α × α → ℝ) (hm : Measurable W)
    (hW : ∀ᵐ p ∂μ.prod μ, W p ∈ Set.Icc 0 1)
    (u : ℕ → α → ℝ) (g : α → ℝ) (hu : ∀ m, Measurable (u m)) (hg : Measurable g)
    (hb : ∀ m, ∀ᵐ x ∂μ, ‖u m x‖ ≤ 1) (hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1)
    (hw : WeakTests μ u g) :
    Tendsto (fun m => quad μ W (u m)) atTop (𝓝 (quad μ W g)) := by
  let K (p : α × α) := 1-2*W p
  have hmK : Measurable K := measurable_const.sub (measurable_const.mul hm)
  have hK : ∀ᵐ p ∂μ.prod μ, ‖K p‖ ≤ 1 := by
    filter_upwards [hW] with p hp
    change |1-2*W p| ≤ 1
    rw [abs_le]; constructor <;> linarith [hp.1,hp.2]
  let T := applyK μ K
  have hc : ∀ᵐ x ∂μ, Tendsto (fun m => T (u m) x) atTop (𝓝 (T g x)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hK] with x hx
    exact hw (fun y => K (x,y)) (hmK.comp measurable_prodMk_left) hx
  have hsq (a : α → ℝ) (ha : Measurable a) (hba : ∀ᵐ x ∂μ, ‖a x‖ ≤ 1) :
      quad μ W a = ∫ x, a x*T a x ∂μ := kernel_quadratic hmK hK ha hba
  have hT (a : α → ℝ) (ha : Measurable a) : Measurable (T a) := applyK_meas hmK ha
  have hTb (a : α → ℝ) (hba : ∀ᵐ x ∂μ, ‖a x‖ ≤ 1) : ∀ᵐ x ∂μ, ‖T a x‖ ≤ 1 := applyK_bound hK hba
  have hdc : Tendsto (fun m => ∫ x, u m x*(T (u m) x - T g x) ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ : α => (0:ℝ))
       (F := fun m x => u m x*(T (u m) x-T g x)) (fun _ => (2:ℝ))
       (fun m => ((hu m).mul ((hT _ (hu m)).sub (hT _ hg))).aestronglyMeasurable)
       (integrable_const 2) (fun m => ?_) ?_
    · simpa using h
    · filter_upwards [hb m,hTb _ (hb m),hTb _ hgb] with x hx hu hg
      rw [norm_mul]
      calc
        _ ≤ 1*‖T (u m) x-T g x‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
        _ ≤ 2 := by linarith [norm_sub_le (T (u m) x) (T g x)]
    · filter_upwards [hc,ae_all_iff.mpr hb] with x hx hp
      apply squeeze_zero_norm (a :=  fun m => ‖T (u m) x - T g x‖)
      · intro m
        simp only [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hp m)
      · simpa using (hx.sub_const (T g x)).norm
  have hwg := hw (T g) (hT _ hg) (hTb _ hgb)
  have hi (m : ℕ) (a : α → ℝ) (ha : Measurable a) (hba : ∀ᵐ x ∂μ, ‖a x‖ ≤ 1) :
      Integrable (fun x => u m x*T a x) μ := by
    apply integ_bounded _ ((hu m).mul (hT _ ha)) 1
    filter_upwards [hb m, hTb _ hba] with x h₁ h₂
    change ‖u m x * T a x‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ h₁ (norm_nonneg _) h₂
  rw [hsq g hg hgb]
  have h := hdc.add hwg
  simp only [zero_add] at h
  apply h.congr'
  refine Eventually.of_forall fun m => ?_
  dsimp only
  rw [hsq _ (hu m) (hb m)]
  simp_rw [mul_sub]
  rw [integral_sub (hi m _ (hu m) (hb m)) (hi m _ hg hgb)]
  ring

/-- The sorted minimizing sequence therefore converges in the actual
editing cost to a feasible fractional partition attaining the infimum. -/
theorem exists_optimal_of_sorted [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : α × α → ℝ) (hWm : Measurable W) (hWb : ∀ᵐ p ∂μ.prod μ, W p ∈ Set.Icc 0 1)
    (f : ℕ → FractionalPartition α μ)
    (hbound : ∀ m i, |quad μ W ((f m).f i)| ≤ 1/((i:ℝ)+1)^2)
    (hmin : Tendsto (fun m => cost μ W (f m)) atTop (𝓝 (tau μ W))) :
    ∃ g : FractionalPartition α μ, cost μ W g = tau μ W := by
  obtain ⟨g,φ,hφ,hg⟩ := fractional_subsequence f
  have hq (i : ℕ) := quad_weak_tendsto W hWm hWb (fun m => (f (φ m)).f i) (g.f i)
    (fun m => (f (φ m)).meas i) (g.meas i) (fun m => (f (φ m)).component_bound i)
    (g.component_bound i) (hg i)
  have ht := sorted_tsum_tendsto (fun m i => quad μ W ((f (φ m)).f i))
    (fun i => quad μ W (g.f i)) hq (fun m i => hbound (φ m) i)
  have hcost : Tendsto (fun m => cost μ W (f (φ m))) atTop (𝓝 (cost μ W g)) :=
    tendsto_const_nhds.add (ht.div_const 2)
  exact ⟨g,tendsto_nhds_unique hcost (hmin.comp hφ.tendsto_atTop)⟩

end ClusterAnalysis
