import ClusterAnalysis.StepLimits
import ClusterAnalysis.RigiditySequence
import ClusterAnalysis.TransferQ
import Clustered.Scope

open MeasureTheory Filter Topology Set
open scoped unitInterval
noncomputable section
namespace ClusterAnalysis
open Clustered

theorem finite_structure_forward (G : (n : ℕ) → Graph n) {δ : ℝ} (hδ : 0<δ)
    (ht : Tendsto (editDensity G) atTop (𝓝 δ)) (hs : Cut.RelativelySharp G) :
    ∃ k : ℕ, 0<k ∧ δ=1/(4*(k:ℝ)) ∧ Cut.PropertyQ G k := by
  have hp : Tendsto (pathDensity G) atTop (𝓝 (δ^2)) := by
    simpa using (normalized_gap_tendsto G hs).add (ht.pow 2)
  obtain ⟨k,hk,hd,hc⟩ := graphon_sequence_forward (stepSequence G) hδ (step_tau_limit G ht) (step_q_limit G hp)
  letI : NeZero k := ⟨hk.ne'⟩
  refine ⟨k,hk,hd,Transfer.propertyQ_of_cutDistance G (stepSequence G) ?_ hc⟩
  intro n hn
  rw [stepSequence_pos]
  exact graphStep_ae (G n)

/-- Theorem 1.3, in terms of ordinary real limits at infinity. The finite graph
sequence, positive edit density and convergence are the only hypotheses. -/
theorem finite_structure_iff (G : (n : ℕ) → Graph n) {δ : ℝ} (hδ : 0<δ)
    (ht : Tendsto (fun n => ((G n).tau:ℝ)/(n:ℝ)^2) atTop (𝓝 δ)) :
    Tendsto (fun n => ((G n).tau:ℝ)^2 / ((n:ℝ)*(G n).paths)) atTop (𝓝 1) ↔
    ∃ k : ℕ, 0<k ∧ δ=1/(4*(k:ℝ)) ∧ Cut.PropertyQ G k := by
  rw [← relativelySharp_iff_ratio G hδ ht]
  exact ⟨finite_structure_forward G hδ ht,fun ⟨k,hk,_,hq⟩ => Cut.propertyQ_sharp G k hk hq⟩

/-- The exact obligation isolated in the earlier finite-only development. -/
theorem structure_necessity : Cut.StructureNecessity := by
  intro G hc hp hs
  obtain ⟨δ,hδ,ht,_⟩ := density_limits G hc hp hs
  obtain ⟨k,hk,_,hq⟩ := finite_structure_forward G hδ ht hs
  exact ⟨k,hk,hq⟩

/-- Lemma (transfer), both implications with the actual two-sided cut distance. -/
theorem cutDistance_iff_propertyQ (G : (n : ℕ) → Graph n) (k : ℕ) [NeZero k] :
    Tendsto (fun n => Graphon.cutDistance (stepSequence G n) (canonicalModel k)) atTop (𝓝 0) ↔
      Cut.PropertyQ G k := by
  constructor
  · apply Transfer.propertyQ_of_cutDistance
    intro n hn
    rw [stepSequence_pos]
    exact graphStep_ae (G n)
  · intro hQ
    have ⟨he,hp⟩ := propertyQ_real_limits G (NeZero.pos k) hQ
    have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
    have hδ : (0:ℝ) < 1/(4*(k:ℝ)) := by positivity
    have h₂ : 1/(16*(k:ℝ)^2) = (1/(4*(k:ℝ)))^2 := by ring
    rw [h₂] at hp
    obtain ⟨j,hj,hv,hcut⟩ := graphon_sequence_forward _ hδ (step_tau_limit G he) (step_q_limit G hp)
    have heq : k=j := by
      have hn : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
      have hm : (j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
      field_simp [hn,hm] at hv
      exact_mod_cast (by linarith : (k:ℝ) = j)
    subst j
    exact hcut

end ClusterAnalysis
