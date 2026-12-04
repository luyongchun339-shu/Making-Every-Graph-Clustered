import Clustered.QuarterLimit
import Clustered.QuarterDensity
import Clustered.QuarterTrace
import Clustered.QuarterRows

/-! The necessity direction of the structural classification at the maximal
editing density 1/4. This is a direct finite-graph proof, with no appeal to
compactness of graphons. -/
namespace Clustered.Quarter
open Cut

private theorem reverse_small (a b : Nat → Int) (p : Nat)
    (h : Small p (fun n => a n-b n)) : Small p (fun n => b n-a n) := by
  intro r
  obtain ⟨N,hN⟩ := h r
  refine ⟨N,fun n hn => ?_⟩
  have hh := hN n hn
  change -((n:Int)^p) ≤ (r:Int)*(a n-b n) ∧ (r:Int)*(a n-b n) ≤ (n:Int)^p at hh
  change -((n:Int)^p) ≤ (r:Int)*(b n-a n) ∧ (r:Int)*(b n-a n) ≤ (n:Int)^p
  simp only [Int.mul_sub] at hh ⊢
  omega

/-- For maximal editing density, relative sharpness implies uniform
half-density over all vertex subsets of each graph. -/
theorem necessary_quarter (G : (n : Nat) → Graph n)
    (ht : Small 2 (fun n => 4*((G n).tau:Int)-(n:Int)^2))
    (hs : RelativelySharp G) : PropertyQ G 1 := by
  have hg := reverse_small (fun n => 4*((G n).tau:Int)) (fun n => (n:Int)^2) 2 ht
  let A := fun n : Nat => (n:Int)^2-4*((G n).tau:Int)
  have hA : Small 2 A := hg
  apply one_block_of_trace G (fun n => 5*A n) (fun n => max_density_lower (G n)) (hA.scale 5)
  have hR := rows_small G hA
  have hT : Small 2 (fun n => sum₂ (List.finRange n) (signed (G n))) := by
    apply hA.dominate 0
    intro n _
    simpa only [form, Int.one_mul, Int.mul_one, A] using full_total_bounds (G n)
  have hP := quarter_paths G ht hs
  have hN : Small 3 (fun n : Nat => (n:Int)*n) := by
    simpa using small_one.raise.raise
  have hE : Small 3 (fun n : Nat => sum₂ (List.finRange n) (fun x y => bit ((G n).edge x y))) := by
    apply hN.dominate 0
    intro n _
    have hh := orderedEdges_bounds (G n)
    have hn : 0 ≤ (n:Int)*n := Int.mul_nonneg (by omega) (by omega)
    omega
  have hsum := ((hP.add (hE.scale 8)).add hT.raise).add hR
  intro r
  obtain ⟨M,hM⟩ := hsum r
  refine ⟨M,fun n hn => ?_⟩
  have hh := hM n hn
  dsimp only at hh ⊢
  rw [signed_trace]
  exact hh

/-- Complete equivalence in Theorem 1.3 for the endpoint δ=1/4. -/
theorem quarter_iff (G : (n : Nat) → Graph n) :
    PropertyQ G 1 ↔ Small 2 (fun n => 4*((G n).tau:Int)-(n:Int)^2) ∧ RelativelySharp G := by
  constructor
  · intro h
    refine ⟨?_,propertyQ_sharp G 1 (by decide) h⟩
    simpa using (propertyQ_densities G 1 h).1
  · rintro ⟨ht,hs⟩
    exact necessary_quarter G ht hs

end Clustered.Quarter
