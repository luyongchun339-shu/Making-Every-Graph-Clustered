import ClusterAnalysis.DensityLimits
import Clustered.Converse

open Filter Topology Clustered Clustered.Cut
noncomputable section
namespace ClusterAnalysis

private theorem weighted_fibers (xs : List α) (b : α → Fin k) (g : Fin k → ℤ) :
    sum xs (fun x => g (b x)) = ∑ i, size xs b i * g i := by
  induction xs with
  | nil => simp [size]
  | cons a xs ih =>
    have h (i : Fin k) : size (a::xs) b i = (if b a=i then 1 else 0) + size xs b i := by
      by_cases h : b a=i <;> simp [size,h,bit]
    simp only [sum_cons,ih,h,add_mul,Finset.sum_add_distrib]
    simp

private theorem small_normalized {d : ℕ} {f : ℕ → ℤ} (h : Small d f) :
    Tendsto (fun n => (f n:ℝ)/(n:ℝ)^d) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  obtain ⟨r,hr⟩ := exists_nat_one_div_lt heps
  obtain ⟨N,hN⟩ := h (r+1)
  refine ⟨N+1,fun n hn => ?_⟩
  have he := hN n (by omega)
  have hnp : 0 < (n:ℝ)^d := pow_pos (by exact_mod_cast (by omega : 0<n)) d
  have hrp : 0 < (r:ℝ)+1 := by positivity
  have ha : -((n:ℝ)^d) ≤ ((r:ℝ)+1)*(f n:ℝ) ∧ ((r:ℝ)+1)*(f n:ℝ) ≤ (n:ℝ)^d := by exact_mod_cast he
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt _ hr
  rw [abs_div,abs_of_pos hnp,div_le_div_iff₀ hnp hrp,one_mul]
  rcases le_or_gt 0 (f n:ℝ) with hpos|hneg
  · rw [abs_of_nonneg hpos,mul_comm]; exact ha.2
  · rw [abs_of_neg hneg]; linarith

/-- Any given sequence split into a fixed number of asymptotically
quasirandom half-density blocks has the stated two moment limits. The
individual block masses may be unequal or zero. The blockwise rectangle
condition even allows a subquadratic number of edges between blocks. -/
theorem unequal_union_limits {k : ℕ} (G : (n : ℕ) → Graph n)
    (b : (n : ℕ) → Fin n → Fin k) (x : Fin k → ℝ) (e : ℕ → ℕ)
    (hmass : ∀ i, Tendsto (fun n => (size (List.finRange n) (b n) i:ℝ)/(n:ℝ)) atTop (𝓝 (x i)))
    (he : Small 2 (fun n => (e n:ℤ))) (hblock : ∀ᶠ n in atTop, BlockClose (G n) (b n) (e n)) :
    Tendsto (editDensity G) atTop (𝓝 ((∑ i, (x i)^2)/4)) ∧
    Tendsto (pathDensity G) atTop (𝓝 ((∑ i, (x i)^3)/16)) := by
  let S (n : ℕ) (i : Fin k) := size (List.finRange n) (b n) i
  let E (n : ℕ) := (k:ℤ)*((k:ℤ)*(e n:ℤ))
  have hE : Small 2 E := (he.scale k).scale k
  have hn : Small 2 (fun n : ℕ => (n:ℤ)) := by simpa using small_one.raise
  obtain ⟨N,hN⟩ := eventually_atTop.mp hblock
  have hz (n) (hn' : N≤n) := close_of_blocks (G n) (b n) (e n) (by positivity) (hN n hn')
  have ht : Small 2 (fun n => 4*((G n).tau:ℤ) - ∑ i, (S n i)^2) := by
    apply ((hE.scale 9).add (hn.scale 2)).dominate N
    intro n hn'
    have h := tau_cut (G n) (b n) (E n) (hz n hn')
    rw [model_pairs,weighted_fibers] at h
    simp only [pow_two] 
    have h0 : 0 ≤ E n := by dsimp [E]; positivity
    exact ⟨h.1,by dsimp [S]; linarith [h.2,Nat.cast_nonneg (α := ℤ) n]⟩
  have hp : Small 3 (fun n => 16*((G n).paths:ℤ) - ∑ i, (S n i)^3) := by
    apply ((hE.raise.scale 12).add (hn.raise.scale 8)).dominate N
    intro n hn'
    have h := paths_cut (G n) (b n) (E n) (hz n hn')
    rw [weighted_fibers (List.finRange n) (b n) (fun i => S n i*S n i)] at h
    have h₃ (i : Fin k) : (S n i)^3 = S n i*(S n i*S n i) := by ring
    simp only [h₃]
    change -(12*((n:ℤ)*E n) + 8*((n:ℤ)*n)) ≤ _ ∧ _ ≤ 12*((n:ℤ)*E n) + 8*((n:ℤ)*n)
    dsimp only [S]
    constructor
    · simpa [mul_assoc] using h.1
    · exact h.2.trans (by nlinarith [sq_nonneg (n:ℤ)])
  have hm (d : ℕ) : Tendsto (fun n => ((∑ i, (S n i)^d : ℤ):ℝ)/(n:ℝ)^d)
      atTop (𝓝 (∑ i, (x i)^d)) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ => (hmass i).pow d)
    simpa only [Int.cast_sum,Int.cast_pow,Finset.sum_div,div_pow,S] using h
  constructor
  · have h := ((small_normalized ht).add (hm 2)).div_const 4
    simp only [zero_add] at h
    apply h.congr
    intro n
    unfold editDensity
    push_cast; ring
  · have h := ((small_normalized hp).add (hm 3)).div_const 16
    simp only [zero_add] at h
    apply h.congr
    intro n
    unfold pathDensity
    push_cast; ring

end ClusterAnalysis
