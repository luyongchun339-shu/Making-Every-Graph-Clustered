import ClusterAnalysis.RandomHoeffding
import Clustered.RandomVariance
import Clustered.ExtremalRange
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real Filter
open scoped Topology
noncomputable section
namespace ClusterAnalysis.Random
open Clustered Clustered.RandomGraph

def meanPaths (n : ℕ) : ℝ := (3/8)*((tripleKeys (List.finRange n)).length:ℝ)

theorem paths_chebyshev_real (n : ℕ) (hn : 0<n) :
    prob n (fun G => sqrt ((n:ℝ)^5) ≤ |(G.paths:ℝ)-meanPaths n|) ≤ 8/(n:ℝ) := by
  classical
  let bad := fun H : Graph n => 64*(n:Int)^5 ≤ (8*(H.paths:Int)-3*((tripleKeys (List.finRange n)).length:Int))^2
  have h := paths_chebyshev n hn
  have hbad (H : Graph n) (hh : sqrt ((n:ℝ)^5) ≤ |(H.paths:ℝ)-meanPaths n|) : bad H := by
    have hc := sq_le_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _) |>.mpr hh
    rw [Real.sq_sqrt (by positivity),sq_abs] at hc
    dsimp [meanPaths] at hc
    have he : (64:ℝ)*(n:ℝ)^5 ≤ (8*(H.paths:ℝ)-3*((tripleKeys (List.finRange n)).length:ℝ))^2 := by nlinarith
    dsimp [bad]
    exact_mod_cast he
  letI : DecidablePred bad := fun H => inferInstanceAs (Decidable (64*(n:Int)^5 ≤ (8*(H.paths:Int)-3*((tripleKeys (List.finRange n)).length:Int))^2))
  apply (prob_mono n hbad).trans
  rw [prob_count,div_le_div_iff₀ (by positivity) (show 0<(n:ℝ) by exact_mod_cast hn)]
  have hs : (space n).length = 2^(edges n).length := samples_length _
  rw [hs] at h
  have he : (n:ℝ)*(sum (space n) (fun f => flag (bad (graph f))):ℝ) ≤ (8:ℝ)*2^(edges n).length := by dsimp [bad]; exact_mod_cast h
  linarith

theorem joint_tail (n : ℕ) (hn : 2≤n) :
    prob n (fun G => (G.tau:ℝ) < (edges n).length/2 - threshold n ∨
      sqrt ((n:ℝ)^5) ≤ |(G.paths:ℝ)-meanPaths n|) ≤ ((n:ℝ)^(3*n))⁻¹+8/(n:ℝ) :=
  (prob_or_le n _ _).trans (add_le_add (union_third_power n hn) (paths_chebyshev_real n (by omega)))

theorem threshold_scale :
    Tendsto (fun n : ℕ => threshold n/(n:ℝ)^2) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => log n/(n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  apply (show Tendsto (fun n : ℕ => sqrt (log n/n)) atTop (𝓝 0) by simpa using hlog.sqrt).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hl := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by dsimp [threshold]; positivity)).mp
  rw [Real.sq_sqrt (by positivity),div_pow,threshold,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hl]
  field_simp

theorem joint_failure_tendsto :
    Tendsto (fun n => prob n (fun G => (G.tau:ℝ) < (edges n).length/2 - threshold n ∨
      sqrt ((n:ℝ)^5) ≤ |(G.paths:ℝ)-meanPaths n|)) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h9 : Tendsto (fun n : ℕ => 9*(n:ℝ)⁻¹) atTop (𝓝 0) := by simpa using hi.const_mul 9
  apply squeeze_zero' (.of_forall (fun n => prob_nonnegative n _)) _ h9
  filter_upwards [eventually_ge_atTop 2] with n hn
  apply (joint_tail n hn).trans
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have he := le_self_pow₀ (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1≤n)) (show 3*n≠0 by omega)
  have hh := inv_anti₀ hn' he
  rw [div_eq_mul_inv]
  linarith

end ClusterAnalysis.Random
