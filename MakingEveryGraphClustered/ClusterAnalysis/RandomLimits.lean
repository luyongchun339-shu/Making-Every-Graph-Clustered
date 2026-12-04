import ClusterAnalysis.RandomConcentration

open Filter Real
open scoped Topology
noncomputable section
namespace ClusterAnalysis.Random
open Clustered Clustered.RandomGraph

private theorem mean_scale : Tendsto (fun n => meanPaths n/(n:ℝ)^3) atTop (𝓝 (1/16)) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => (1-3*(n:ℝ)⁻¹+2*((n:ℝ)⁻¹)^2)/16) atTop (𝓝 (1/16)) := by
    convert (((tendsto_const_nhds.sub (hi.const_mul 3)).add ((hi.pow 2).const_mul 2)).div_const 16) using 1 <;> norm_num
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hT := tripleKeys_count (List.finRange n)
  simp only [List.length_finRange] at hT
  have h₁ : 6*((tripleKeys (List.finRange n)).length:ℝ)+3*(n:ℝ)^2=(n:ℝ)^3+2*n := by exact_mod_cast hT
  dsimp [meanPaths]
  field_simp
  nlinarith

private theorem path_window : Tendsto (fun n : ℕ => sqrt ((n:ℝ)^5)/(n:ℝ)^3) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply (show Tendsto (fun n : ℕ => sqrt ((n:ℝ)⁻¹)) atTop (𝓝 0) by simpa using hi.sqrt).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt (by positivity)]
  field_simp

/-- Joint convergence in probability, on the original random graphs, of the
two normalized counts, with the constants from the manuscript. -/
theorem random_density_limits (eps : ℝ) (heps : 0<eps) :
    Tendsto (fun n => prob n (fun G =>
      eps ≤ |(G.tau:ℝ)/(n:ℝ)^2-1/4| ∨ eps ≤ |(G.paths:ℝ)/(n:ℝ)^3-1/16|)) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hτ : Tendsto (fun n : ℕ => threshold n/(n:ℝ)^2+(n:ℝ)⁻¹/4) atTop (𝓝 0) := by simpa using threshold_scale.add (hi.div_const 4)
  have hP : Tendsto (fun n : ℕ => sqrt ((n:ℝ)^5)/(n:ℝ)^3+|meanPaths n/(n:ℝ)^3-1/16|) atTop (𝓝 0) := by
    simpa using path_window.add (mean_scale.sub_const (1/16)).abs
  apply squeeze_zero' (.of_forall (fun n => prob_nonnegative n _)) _ joint_failure_tendsto
  filter_upwards [eventually_ge_atTop 2,hτ.eventually_lt_const heps,hP.eventually_lt_const heps] with n hn hA hB
  apply prob_mono
  intro G hbad
  by_contra hgood
  push_neg at hgood
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hC := G.edit_range
  have he := pairVisits_formula (List.finRange n)
  rw [←keys_count] at he
  change 2*(edges n).length + (List.finRange n).length = (List.finRange n).length^2 at he
  rw [List.length_finRange] at he
  have he' : 2*((edges n).length:ℝ)+(n:ℝ)=(n:ℝ)^2 := by exact_mod_cast he
  have hC' : 4*(G.tau:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (hC.trans (show n*(n-1) ≤ n^2 by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..)))
  rcases hbad with ht | hp
  · have hu := (div_le_iff₀ (show 0<(n:ℝ)^2 by positivity)).mpr (show (G.tau:ℝ) ≤ (1/4)*(n:ℝ)^2 by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hu)] at ht
    have ha : 1/4-(G.tau:ℝ)/(n:ℝ)^2 ≤ threshold n/(n:ℝ)^2+(n:ℝ)⁻¹/4 := by
      field_simp
      linarith [hgood.1]
    linarith
  · have hp' : |(G.paths:ℝ)/(n:ℝ)^3-meanPaths n/(n:ℝ)^3| ≤ sqrt ((n:ℝ)^5)/(n:ℝ)^3 := by
      rw [←sub_div,abs_div,abs_of_pos (show 0<(n:ℝ)^3 by positivity)]
      exact div_le_div_of_nonneg_right hgood.2.le (by positivity)
    linarith [abs_sub_le ((G.paths:ℝ)/(n:ℝ)^3) (meanPaths n/(n:ℝ)^3) (1/16:ℝ)]

/-- The sharpness ratio itself converges in probability to one in G(n,1/2). -/
theorem random_ratio_limit (eps : ℝ) (heps : 0<eps) :
    Tendsto (fun n => prob n (fun G => eps ≤ |(G.tau:ℝ)^2/((n:ℝ)*G.paths)-1|)) atTop (𝓝 0) := by
  let f := fun p : ℝ × ℝ => p.1^2/p.2
  let u : ℝ × ℝ := (1/4,1/16)
  have hf : ContinuousAt f u :=
    (continuousAt_fst.pow 2).div continuousAt_snd (by norm_num [u])
  obtain ⟨eta,heta,hmap⟩ := Metric.continuousAt_iff.mp hf eps heps
  apply squeeze_zero' (.of_forall (fun n => prob_nonnegative n _)) _ (random_density_limits eta heta)
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply prob_mono
  intro G hbad
  by_contra hgood
  push_neg at hgood
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  let p : ℝ × ℝ := ((G.tau:ℝ)/(n:ℝ)^2,(G.paths:ℝ)/(n:ℝ)^3)
  have hdist : dist p u < eta := by simpa [p,u,Prod.dist_eq,Real.dist_eq,max_lt_iff] using hgood
  have h := hmap hdist
  rw [Real.dist_eq] at h
  have hu : f u = 1 := by norm_num [f,u]
  have hp : f p = (G.tau:ℝ)^2/((n:ℝ)*G.paths) := by
    dsimp [p,f]
    by_cases hz : G.paths=0
    · simp [hz]
    · field_simp
  rw [hu,hp] at h
  exact (not_lt_of_ge hbad) h

end ClusterAnalysis.Random
