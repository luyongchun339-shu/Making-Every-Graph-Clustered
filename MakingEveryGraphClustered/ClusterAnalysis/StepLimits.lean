import ClusterAnalysis.FiniteEditing
import ClusterAnalysis.DensityLimits
import Clustered.Runtime

open MeasureTheory Set Filter Topology
open scoped unitInterval
noncomputable section
namespace ClusterAnalysis
open Clustered

/-- The extra n=0 index is immaterial for convergence at infinity. -/
def stepSequence (G : (n : ℕ) → Graph n) (n : ℕ) : GraphonI :=
  if h : n=0 then Graphon.zero else
    letI : NeZero n := ⟨h⟩
    graphStep (G n)

theorem stepSequence_pos (G : (n : ℕ) → Graph n) (n : ℕ) [NeZero n] :
    stepSequence G n = graphStep (G n) := by simp [stepSequence,NeZero.ne n]

private theorem tau_difference (G : (n : ℕ) → Graph n) :
    Tendsto (fun n => graphonTau (stepSequence G n) - editDensity G n) atTop (𝓝 0) := by
  have low : ∀ᶠ n : ℕ in atTop, 0 ≤ graphonTau (stepSequence G n) - editDensity G n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    letI : NeZero n := ⟨by omega⟩
    rw [stepSequence_pos]; exact sub_nonneg.mpr (graphStep_tau_lower (G n))
  have high : ∀ᶠ n : ℕ in atTop, graphonTau (stepSequence G n) - editDensity G n ≤ 1/(n:ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    letI : NeZero n := ⟨by omega⟩
    rw [stepSequence_pos]
    have h' := graphStep_tau_upper (G n)
    unfold editDensity
    have hz : 1 / (2*(n:ℝ)) ≤ 1/(n:ℝ) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  exact squeeze_zero' low high (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))


private theorem q_difference (G : (n : ℕ) → Graph n) :
    Tendsto (fun n => graphonQ (stepSequence G n) - pathDensity G n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ((G n).edges:ℝ)/(n:ℝ)^3) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall (fun _ => by positivity)) _ (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have he := (G n).edges_le_visits
    have hp := pairVisits_formula (List.finRange n)
    simp only [List.length_finRange] at hp
    have he' : ((G n).edges:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (by omega : (G n).edges ≤ n^2)
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    calc
      _ ≤ (n:ℝ)^2/(n:ℝ)^3 := by gcongr
      _ = _ := by field_simp
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  letI : NeZero n := ⟨by omega⟩
  simp [Function.comp_def,stepSequence_pos,graphStep_q,pathDensity,add_div]

theorem step_tau_limit (G : (n : ℕ) → Graph n) {d : ℝ} (h : Tendsto (editDensity G) atTop (𝓝 d)) :
    Tendsto (graphonTau ∘ stepSequence G) atTop (𝓝 d) := by
  simpa [Function.comp_def] using (tau_difference G).add h

theorem finite_tau_limit (G : (n : ℕ) → Graph n) {d : ℝ} (h : Tendsto (graphonTau ∘ stepSequence G) atTop (𝓝 d)) :
    Tendsto (editDensity G) atTop (𝓝 d) := by
  simpa [Function.comp_def] using h.sub (tau_difference G)

theorem step_q_limit (G : (n : ℕ) → Graph n) {d : ℝ} (h : Tendsto (pathDensity G) atTop (𝓝 d)) :
    Tendsto (graphonQ ∘ stepSequence G) atTop (𝓝 d) := by
  simpa [Function.comp_def] using (q_difference G).add h

theorem finite_q_limit (G : (n : ℕ) → Graph n) {d : ℝ} (h : Tendsto (graphonQ ∘ stepSequence G) atTop (𝓝 d)) :
    Tendsto (pathDensity G) atTop (𝓝 d) := by
  simpa [Function.comp_def] using h.sub (q_difference G)

end ClusterAnalysis
