import ClusterAnalysis.Basic
import ClusterAnalysis.OptimalCompact

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

namespace ClusterAnalysis

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem FractionalPartition.component_bound (f : FractionalPartition α μ) (i : ℕ) :
    ∀ᵐ x ∂μ, ‖f.f i x‖ ≤ 1 := by
  have hn := ae_all_iff.mpr f.nonneg
  filter_upwards [f.sum_le (i+1),hn] with x hx hp
  rw [Real.norm_eq_abs, abs_of_nonneg (hp i)]
  exact (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_range.mpr (by omega : i < i+1))).trans hx

theorem FractionalPartition.memLtwo (f : FractionalPartition α μ) (i : ℕ) :
    MemLp (f.f i) 2 μ := MemLp.of_bound (f.meas i).aestronglyMeasurable 1 (f.component_bound i)

private noncomputable def FVec (f : FractionalPartition α μ) (i : ℕ) : Lp ℝ 2 μ :=
  (f.memLtwo i).toLp (f.f i)

private theorem FVec_coe (f : FractionalPartition α μ) (i : ℕ) :
    (FVec f i : α → ℝ) =ᵐ[μ] f.f i := (f.memLtwo i).coeFn_toLp

private theorem FVec_norm (f : FractionalPartition α μ) (i : ℕ) : ‖FVec f i‖ ≤ 1 := by
  have h : ∀ᵐ x ∂μ, ‖FVec f i x‖ ≤ 1 :=
    by
    filter_upwards [FVec_coe f i, f.component_bound i] with x hx h using hx.symm ▸ h
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (show 0 ≤ (1:ℝ) by norm_num) h

/-- Testing against bounded measurable functions. The uniform bound 1 is
sufficient for kernel sections and indicators of measurable sets. -/
def WeakTests (μ : Measure α) (u : ℕ → α → ℝ) (g : α → ℝ) : Prop :=
  ∀ h : α → ℝ, Measurable h → (∀ᵐ x ∂μ, ‖h x‖ ≤ 1) →
    Tendsto (fun m => ∫ x, u m x * h x ∂μ) atTop (𝓝 (∫ x, g x * h x ∂μ))

/-- A common weakly convergent subsequence of all block coordinates, with
a limit that is again a fractional partition. -/
theorem fractional_subsequence [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (f : ℕ → FractionalPartition α μ) :
    ∃ (g : FractionalPartition α μ) (φ : ℕ → ℕ), StrictMono φ ∧
       ∀ i, WeakTests μ (fun m => (f (φ m)).f i) (g.f i) := by
  obtain ⟨v,φ,hφ,hv⟩ := weak_subsequence (fun m i => FVec (f m) i) (fun m i => FVec_norm (f m) i)
  have hint (i : ℕ) : Integrable (v i) μ := (Lp.memLp (v i)).integrable (by norm_num)
  have hs (i : ℕ) (s : Set α) (h : MeasurableSet s) :
      Tendsto (fun m => ∫ x in s, (f (φ m)).f i x ∂μ) atTop (𝓝 (∫ x in s, v i x ∂μ)) := by
    let h' := indicatorConstLp 2 h (measure_ne_top μ s) (1:ℝ)
    have he (w : Lp ℝ 2 μ) : ⟪w,h'⟫_ℝ = ∫ x in s, w x ∂μ := by
      rw [real_inner_comm]; exact L2.inner_indicatorConstLp_one h _ w
    have hh := hv i h'
    simp only [he] at hh
    apply hh.congr'
    exact Eventually.of_forall fun m => integral_congr_ae (ae_restrict_of_ae (FVec_coe (f (φ m)) i))
  have hp (i : ℕ) : ∀ᵐ x ∂μ, 0 ≤ v i x := by
    apply ae_nonneg_of_forall_setIntegral_nonneg (hint i)
    intro s h _
    exact ge_of_tendsto' (hs i s h) (fun m => setIntegral_nonneg_of_ae ((f (φ m)).nonneg i))
  have hsum (N : ℕ) : ∀ᵐ x ∂μ, ∑ i ∈ Finset.range N, v i x ≤ 1 := by
    apply ae_le_of_forall_setIntegral_le (integrable_finsetSum _ (fun i _ => hint i)) (integrable_const (1:ℝ))
    intro s h _
    simp only [integral_finsetSum (Finset.range N) (fun i _ => (hint i).integrableOn)]
    apply le_of_tendsto' (tendsto_finsetSum _ (fun i _ => hs i s h))
    intro m
    have hf (i : ℕ) : Integrable ((f (φ m)).f i) μ := ((f (φ m)).memLtwo i).integrable (by norm_num)
    rw [← integral_finsetSum _ (fun i _ => (hf i).integrableOn)]
    exact setIntegral_mono_ae (integrable_finsetSum _ (fun i _ => hf i)).integrableOn
       (integrable_const (1:ℝ)).integrableOn ((f (φ m)).sum_le N)
  let g : FractionalPartition α μ :=
    ⟨fun i x => v i x,fun i => (Lp.stronglyMeasurable (v i)).measurable,hp,hsum⟩
  refine ⟨g,φ,hφ,?_⟩
  intro i h hm hb
  have hmem : MemLp h 2 μ := MemLp.of_bound hm.aestronglyMeasurable 1 hb
  let w := hmem.toLp h
  have hw : (w : α → ℝ) =ᵐ[μ] h := hmem.coeFn_toLp
  have he (a : Lp ℝ 2 μ) : ⟪a,w⟫_ℝ = ∫ x, a x*h x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    simp [hx,mul_comm]
  have hh := hv i w
  simp only [he] at hh
  apply hh.congr'
  exact Eventually.of_forall fun m => integral_congr_ae ((FVec_coe (f (φ m)) i).mul (EventuallyEq.rfl (f := h)))

end ClusterAnalysis
