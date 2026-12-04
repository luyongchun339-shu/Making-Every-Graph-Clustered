import ClusterAnalysis.RigidityAlignment
import ClusterAnalysis.PathContinuity

open MeasureTheory Filter Set Topology
noncomputable section
namespace ClusterAnalysis

theorem graphon_cut_subsequence (W : ℕ → GraphonI) :
    ∃ (V : GraphonI) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => Graphon.cutDistance (W (φ n)) V) atTop (𝓝 0) := by
  obtain ⟨V,φ,hφ,h⟩ := Graphon.compact W
  refine ⟨V,φ,hφ,Metric.tendsto_atTop.mpr (fun ε hε => ?_)⟩
  obtain ⟨N,hN⟩ := h ε hε
  exact ⟨N,fun n hn => by simpa [Real.dist_eq,abs_of_nonneg (Graphon.cutDistance_nonneg ..)] using hN n hn⟩

private theorem real_of_cut {F : GraphonI → ℝ} {C : ℝ}
    (hF : ∀ U V, |F U-F V| ≤ C*Graphon.cutDistance U V)
    {U : ℕ → GraphonI} {V : GraphonI} (h : Tendsto (fun n => Graphon.cutDistance (U n) V) atTop (𝓝 0)) :
    Tendsto (F ∘ U) atTop (𝓝 (F V)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun n => C*Graphon.cutDistance (U n) V) (fun _ => dist_nonneg) (fun n => ?_) ?_
  · simpa only [Real.dist_eq,Function.comp_apply] using hF (U n) V
  · simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul h

theorem cut_convergence_densities {W : ℕ → GraphonI} {U : GraphonI}
    (h : Tendsto (fun n => Graphon.cutDistance (W n) U) atTop (𝓝 0)) :
    Tendsto (graphonTau ∘ W) atTop (𝓝 (graphonTau U)) ∧
    Tendsto (graphonQ ∘ W) atTop (𝓝 (graphonQ U)) :=
  ⟨real_of_cut tau_cutDistance_lipschitz h,real_of_cut q_cutDistance_lipschitz h⟩

/-- Compactness and the uniqueness of the integer fixed by the limiting edit density
turn classification of individual extremizers into convergence of the entire sequence. -/
theorem classified_limits_converge (W : ℕ → GraphonI) {δ : ℝ}
    (ht : Tendsto (graphonTau ∘ W) atTop (𝓝 δ))
    (hq : Tendsto (graphonQ ∘ W) atTop (𝓝 (δ^2)))
    (classification : ∀ V : GraphonI, graphonTau V=δ → graphonQ V=δ^2 →
       ∃ (k : ℕ) (hk : 0<k), δ = 1/(4*(k:ℝ)) ∧
         Graphon.cutDistance V (@canonicalModel k ⟨hk.ne'⟩)=0) :
    ∃ (k : ℕ) (hk : 0<k), δ = 1/(4*(k:ℝ)) ∧
      Tendsto (fun n => Graphon.cutDistance (W n) (@canonicalModel k ⟨hk.ne'⟩)) atTop (𝓝 0) := by
  have extract (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) :
      ∃ (k : ℕ) (hk : 0<k) (u : ℕ → ℕ), δ=1/(4*(k:ℝ)) ∧
        Tendsto (fun n => Graphon.cutDistance (W (s (u n))) (@canonicalModel k ⟨hk.ne'⟩)) atTop (𝓝 0) := by
    obtain ⟨V,u,hu,hcut⟩ := graphon_cut_subsequence (W ∘ s)
    have h := cut_convergence_densities hcut
    have htv : graphonTau V = δ := tendsto_nhds_unique h.1 ((ht.comp hs).comp hu.tendsto_atTop)
    have hqv : graphonQ V = δ^2 := tendsto_nhds_unique h.2 ((hq.comp hs).comp hu.tendsto_atTop)
    obtain ⟨k,hk,he,hmodel⟩ := classification V htv hqv
    refine ⟨k,hk,u,he,squeeze_zero (fun _ => Graphon.cutDistance_nonneg ..) (fun n => ?_) hcut⟩
    simpa only [hmodel,add_zero,Function.comp_apply] using
        Graphon.cutDistance_triangle (W (s (u n))) V (@canonicalModel k ⟨hk.ne'⟩)
  obtain ⟨k,hk,_,he,_⟩ := extract id tendsto_id
  refine ⟨k,hk,he,tendsto_of_subseq_tendsto (fun s hs => ?_)⟩
  obtain ⟨j,hj,u,he',hu⟩ := extract s hs
  have hkj : k=j := by
    have hi : (4*(k:ℝ))⁻¹ = (4*(j:ℝ))⁻¹ := by simpa only [one_div] using he.symm.trans he'
    have h' := inv_injective hi
    exact_mod_cast (show (k:ℝ)=(j:ℝ) by linarith)
  subst j
  exact ⟨u,hu⟩

end ClusterAnalysis
