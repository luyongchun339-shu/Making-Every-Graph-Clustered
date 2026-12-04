import ClusterAnalysis.Main
import Clustered.Equality
import Clustered.PaperIdentity
import Clustered.ProbeCount
import Clustered.RandomVariance
import Clustered.ExtremalRange
import Clustered.TriplePolynomial

open Filter Topology
noncomputable section
namespace ClusterAnalysis
open Clustered

/-- The finite inequality and the complete finite equality criterion. -/
theorem finite_inequality (G : Graph n) :
    G.tau^2 ≤ n*G.paths ∧ (G.tau^2 = n*G.paths ↔ G.IsCluster) :=
  ⟨G.tau_bound,G.equality_iff⟩

/-- Both disagreement-degree bounds of Lemma 3.2, with the denominator cleared. -/
theorem local_degree_bounds (G : Graph n) (b : Partition n) (h : G.LocalOptimal b) :
    4*(G.cost b : ℤ)^2 ≤ (n:ℤ)*sum (List.finRange n) (fun v => G.degreeError b v ^ 2) ∧
    sum (List.finRange n) (fun v => G.degreeError b v ^ 2) ≤ 4*(G.paths:ℤ)-2*G.internalErrors b := by
  constructor
  · have hc := sum_cauchy (List.finRange n) (G.degreeError b)
    rw [G.degree_sum, List.length_finRange] at hc
    simp only [← sq] at hc
    nlinarith only [hc]
  · have hD := sum_nonneg (List.finRange n) (fun v _ => G.weightedDelta_nonneg b h v)
    rw [G.counting_identity] at hD
    linarith

/-- No real constant below 1 works for all graph orders. The witness comes
from the fair independent-edge random graph used in the manuscript. -/
theorem best_real_constant {c : ℝ} (hc : c < 1) :
    ∃ (n : ℕ) (G : Graph n), c * ((n:ℝ)*G.paths) < (G.tau:ℝ)^2 := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
  obtain ⟨n,f,_,h⟩ := RandomGraph.random_best_constant m (m+1) (Nat.lt_succ_self _)
  let G := RandomGraph.graph f
  have hb : (m:ℝ)*((n:ℝ)*G.paths) < ((m:ℝ)+1)*(G.tau:ℝ)^2 := by exact_mod_cast h
  refine ⟨n,G,?_⟩
  have hp : 0 < (m:ℝ)+1 := by positivity
  have hl : c ≤ (m:ℝ)/((m:ℝ)+1) := by
    apply (le_div_iff₀ hp).mpr
    have := (div_lt_iff₀ hp).mp hm
    linarith
  calc
    _ ≤ ((m:ℝ)/((m:ℝ)+1))*((n:ℝ)*G.paths) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ < _ := by
      rw [div_mul_eq_mul_div,(div_lt_iff₀ hp)]
      linarith

/-- The deterministic implementation, its exact mathematical specification,
and its fifth-degree upper bound in the paper's unit-cost model. -/
theorem deterministic_algorithm (G : Graph n) (hn : 0<n) :
    G.cost (fun i => (Probes.solve G).1.state[i]) ^ 2 ≤ n*G.paths ∧
      (Probes.solve G).2 ≤ 198*n^5 := by
  constructor
  · rw [Probes.solve_refines]
    exact G.solve_bound
  · exact Probes.solve_probes G hn

theorem induced_path_free_iff (G : Graph n) : G.paths=0 ↔ G.IsCluster := by
  constructor
  · intro h
    apply G.tau_zero_iff.mp
    have hb := G.tau_bound
    rw [h,mul_zero] at hb
    exact (Nat.pow_eq_zero.mp (Nat.le_zero.mp hb)).1
  · exact fun h => Graph.IsCluster.paths_zero G h

/-- The induced removal bound for the path on three vertices, in the paper's normalization. -/
theorem induced_removal_bound (G : Graph n) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ε*(n:ℝ)^2 ≤ G.tau) : ε^2*(n:ℝ)^3 ≤ G.paths := by
  by_cases hn : n = 0
  · subst n
    simp
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hp : (G.tau:ℝ)^2 ≤ (n:ℝ)*G.paths := by exact_mod_cast G.tau_bound
  have hs := pow_le_pow_left₀ (show 0 ≤ ε*(n:ℝ)^2 by positivity) h 2
  apply (mul_le_mul_iff_right₀ hn').mp
  nlinarith only [hs,hp]

end ClusterAnalysis
