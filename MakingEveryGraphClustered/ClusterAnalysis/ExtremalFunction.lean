import ClusterAnalysis.DensityAttainable

open MeasureTheory Set Filter Topology
open scoped unitInterval
noncomputable section
namespace ClusterAnalysis

/-- The extremal induced-path density at a prescribed cluster-edit density. -/
def extremalPathDensity (δ : ℝ) : ℝ := sInf {p | AttainableDensities δ p}

private theorem graphon_lower_bound (W : GraphonI) : (graphonTau W)^2 ≤ graphonQ W := by
  have h := graphon_edit_bound (μ := volume) (repr W) (measurable_repr W) (repr_unit W) (repr_symm W)
  simpa only [tau_congr_kernel (repr_ae W),q_congr_kernel (repr_ae W),graphonTau,graphonQ] using h

theorem attainable_lower_bound {δ p : ℝ} (h : AttainableDensities δ p) : δ^2 ≤ p := by
  obtain ⟨W,rfl,rfl⟩ := (attainable_iff_graphon δ p).mp h
  exact graphon_lower_bound W

/-- Every edit density in the entire feasible interval occurs. The constant
kernel of density `2*δ` realizes it because its optimal partition is dust. -/
theorem attainable_density_exists {δ : ℝ} (hδ : δ ∈ Icc (0:ℝ) (1/4)) :
    ∃ p, AttainableDensities δ p := by
  let F := fun _ : I×I => 2*δ
  have hmeas : Measurable F := measurable_const
  have hunit (p : I×I) : F p ∈ Icc (0:ℝ) 1 := ⟨by dsimp [F]; linarith [hδ.1],by dsimp [F]; linarith [hδ.2]⟩
  let W := bundle volume F hmeas (fun _ _ => rfl) hunit
  have hW : W.toAEEqFun =ᵐ[volume.prod volume] F := bundle_ae _ _ _ _
  refine ⟨graphonQ W,(attainable_iff_graphon _ _).mpr ⟨W,?_,rfl⟩⟩
  unfold graphonTau
  rw [tau_congr_kernel hW]
  have he : (∫ p, F p ∂volume.prod volume)/2 = δ := by simp [F]
  have hl : δ ≤ tau volume F := by
    apply le_csInf (Set.range_nonempty_iff_nonempty.mpr ⟨dust volume⟩)
    rintro _ ⟨f,rfl⟩
    have hnon (i : ℕ) : 0 ≤ quad volume F (f.f i) := by
      apply integral_nonneg_of_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (f.nonneg i),
        Measure.quasiMeasurePreserving_snd.ae (f.nonneg i)] with p hx hy
      exact mul_nonneg (mul_nonneg (by dsimp [F]; linarith [hδ.2]) hx) hy
    unfold cost
    rw [he]
    exact le_add_of_nonneg_right (div_nonneg (tsum_nonneg hnon) (by norm_num))
  apply le_antisymm _ hl
  calc
    _ ≤ _ := tau_le_cost F (.of_forall hunit) (dust volume)
    _ = δ := (cost_dust _ _).trans he

private theorem attainable_bddBelow (δ : ℝ) : BddBelow {p | AttainableDensities δ p} :=
  ⟨δ^2,fun _ h => attainable_lower_bound h⟩

/-- Compactness shows that the infimum in the finite-graph definition is attained. -/
theorem extremalPathDensity_isLeast {δ : ℝ} (hδ : δ ∈ Icc (0:ℝ) (1/4)) :
    IsLeast {p | AttainableDensities δ p} (extremalPathDensity δ) := by
  have hn : {p | AttainableDensities δ p}.Nonempty := attainable_density_exists hδ
  obtain ⟨u,_,hu,hm⟩ := exists_seq_tendsto_sInf hn (attainable_bddBelow δ)
  choose U hτ hq using fun n => (attainable_iff_graphon δ (u n)).mp (hm n)
  obtain ⟨V,s,hs,hcut⟩ := graphon_cut_subsequence U
  have hv := cut_convergence_densities hcut
  have h₁ : graphonTau V=δ := tendsto_nhds_unique hv.1
    (show Tendsto (graphonTau ∘ (fun n => U (s n))) atTop (𝓝 δ) by
      simp [Function.comp_def,hτ])
  have h₂ : graphonQ V = extremalPathDensity δ := tendsto_nhds_unique hv.2
    (show Tendsto (graphonQ ∘ (fun n => U (s n))) atTop (𝓝 (extremalPathDensity δ)) by
      simpa [Function.comp_def,hq,extremalPathDensity] using hu.comp hs.tendsto_atTop)
  exact ⟨(attainable_iff_graphon _ _).mpr ⟨V,h₁,h₂⟩,fun _ h => csInf_le (attainable_bddBelow δ) h⟩

theorem extremalPathDensity_lower {δ : ℝ} (hδ : δ ∈ Icc (0:ℝ) (1/4)) :
    δ^2 ≤ extremalPathDensity δ :=
  attainable_lower_bound (extremalPathDensity_isLeast hδ).1

theorem extremalPathDensity_equality_iff {δ : ℝ} (hδ : 0<δ) (hu : δ ≤ 1/4) :
    extremalPathDensity δ = δ^2 ↔ ∃ (k : ℕ) (_ : 0<k), δ=1/(4*(k:ℝ)) := by
  have hd := extremalPathDensity_isLeast (show δ ∈ Icc (0:ℝ) (1/4) from ⟨hδ.le,hu⟩)
  constructor
  · intro he
    obtain ⟨W,hτ,hq⟩ := (attainable_iff_graphon _ _).mp hd.1
    obtain ⟨k,hk,hδk,_⟩ := positive_equality_canonical W (hτ ▸ hδ) (by rw [hτ,hq,he])
    exact ⟨k,hk,hτ.symm.trans hδk⟩
  · rintro ⟨k,hk,rfl⟩
    letI : NeZero k := ⟨hk.ne'⟩
    have hv := canonicalModel_values k
    have hq : graphonQ (canonicalModel k) = (1/(4*(k:ℝ)))^2 := by rw [hv.2]; ring
    have ha := (attainable_iff_graphon _ _).mpr ⟨canonicalModel k,hv.1,hq⟩
    exact le_antisymm (hd.2 ha) (attainable_lower_bound hd.1)

/-- The final open problem of the manuscript, stated as a proposition. -/
def conjecturedExtremalFunction : Prop :=
  ∀ (k : ℕ) (_ : 0<k) (δ a b : ℝ),
    1/(4*((k:ℝ)+1)) ≤ δ → δ ≤ 1/(4*(k:ℝ)) → 0 ≤ b → b ≤ a →
    (k:ℝ)*a+b=1 → (k:ℝ)*a^2+b^2=4*δ →
    extremalPathDensity δ=((k:ℝ)*a^3+b^3)/16

end ClusterAnalysis
