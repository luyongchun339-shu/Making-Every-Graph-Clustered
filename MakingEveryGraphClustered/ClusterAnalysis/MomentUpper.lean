import ClusterAnalysis.MomentModels
import ClusterAnalysis.ExtremalFunction

noncomputable section
namespace ClusterAnalysis

/-- The unequal-block construction gives an upper bound for the unrestricted
extremal function at every point of the finite moment simplex. -/
theorem block_moment_upper {k : ℕ} (x : Fin k → ℝ) (h0 : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i=1) :
    extremalPathDensity ((∑ i, (x i)^2)/4) ≤ (∑ i, (x i)^3)/16 := by
  apply csInf_le (s := {p : ℝ | AttainableDensities ((∑ i, (x i)^2)/4) p}) _ (block_moments_attainable x h0 h1)
  exact ⟨_,fun _ hp => attainable_lower_bound hp⟩

/-- The upper-bound half of the open question holds for every proposed
profile with one exceptional block. -/
theorem proposed_profile_upper (k : ℕ) (a b δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : (k:ℝ)*a+b=1) (h2 : (k:ℝ)*a^2+b^2=4*δ) :
    extremalPathDensity δ ≤ ((k:ℝ)*a^3+b^3)/16 := by
  let x : Fin (k+1) → ℝ := Fin.cons b (fun _ => a)
  have hnon (i : Fin (k+1)) : 0 ≤ x i := by
    refine Fin.cases hb (fun _ => ha) i
  have hsum : ∑ i,x i=1 := by simp [x,Fin.sum_univ_succ]; linarith
  have hs (d : ℕ) : ∑ i, (x i)^d = (k:ℝ)*a^d+b^d := by
    simp [x,Fin.sum_univ_succ,add_comm]
  have h := block_moment_upper x hnon hsum
  rw [hs,hs,h2,show 4*δ/4=δ by ring] at h
  exact h

end ClusterAnalysis
