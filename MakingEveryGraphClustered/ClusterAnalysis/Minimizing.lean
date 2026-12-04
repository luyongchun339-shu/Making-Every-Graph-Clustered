import ClusterAnalysis.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IsLUB

open MeasureTheory Filter Set Topology
open scoped BigOperators
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

private def pad {n : ℕ} (a : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n then a ⟨i,hi⟩ else 0

private lemma pad_sum {n : ℕ} (a : Fin n → ℝ) :
    ∑ i ∈ Finset.range n, pad a i = ∑ i, a i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [pad]

private lemma pad_sum_le {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (M : ℕ) :
    ∑ i ∈ Finset.range M, pad a i ≤ ∑ i, a i := by
  rw [← pad_sum]
  rcases le_total M n with h|h
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    intro i _ _
    unfold pad
    split <;> simp [ha]
  · apply le_of_eq
    symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro i _ hi
    simp_all [pad]

private def reorder (f : FractionalPartition α μ) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    FractionalPartition α μ where
  f i x := pad (fun j => f.f (σ j) x) i
  meas i := by
    unfold pad
    split <;> first | apply f.meas | apply measurable_const
  nonneg i := by
    unfold pad
    split <;> first | apply f.nonneg | simp
  sum_le M := by
    filter_upwards [ae_all_iff.mpr f.nonneg, f.sum_le n] with x hx hsum
    apply (pad_sum_le _ (fun j => hx (σ j)) M).trans
    rw [Equiv.sum_comp σ (fun j : Fin n => f.f j x), Fin.sum_univ_eq_sum_range (fun j => f.f j x) n]
    exact hsum

private def sortingPerm (f : FractionalPartition α μ) (n : ℕ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun j : Fin n => -(∫ x, f.f j x ∂μ))

private theorem sorted_partial_cost (f : FractionalPartition α μ) (W : α × α → ℝ)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    cost μ W (reorder f n σ) =
      (∫ p, W p ∂μ.prod μ)/2 + (∑ i ∈ Finset.range n, quad μ W (f.f i))/2 := by
  have hz (i : ℕ) (hi : ¬ i < n) : quad μ W ((reorder f n σ).f i) = 0 := by
    simp [reorder,pad,hi,quad]
  unfold cost
  rw [tsum_eq_sum (s := Finset.range n) (fun i hi => hz i (by simpa using hi))]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  simpa [reorder,pad] using (Equiv.sum_comp σ (fun j : Fin n => quad μ W (f.f j)))

private theorem sorted_rank (f : FractionalPartition α μ) (n i : ℕ) :
    (∫ x, (reorder f n (sortingPerm f n)).f i x ∂μ) ≤ 1 / ((i:ℝ)+1) := by
  let g := reorder f n (sortingPerm f n)
  change (∫ x, g.f i x ∂μ) ≤ _
  by_cases hi : i < n
  · have hmon := Tuple.monotone_sort (fun j : Fin n => -(∫ x, f.f j x ∂μ))
    have hm (j : ℕ) (hj : j ≤ i) : (∫ x, g.f i x ∂μ) ≤ ∫ x, g.f j x ∂μ := by
      have hjn : j < n := lt_of_le_of_lt hj hi
      have hc := hmon (show (⟨j,hjn⟩ : Fin n) ≤ ⟨i,hi⟩ from hj)
      simpa [g,reorder,pad,sortingPerm,hi,hjn,Function.comp_def] using hc
    have hs : (∑ _j ∈ Finset.range (i+1), ∫ x, g.f i x ∂μ) ≤ 1 :=
      (Finset.sum_le_sum (fun j hj => hm j (by simpa using Finset.mem_range.mp hj))).trans
        (g.mass_sum_le (i+1))
    simp at hs
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  · simp [g,reorder,pad,hi]
    positivity

/-- Finite truncations with block masses in decreasing order have the same infimum
as arbitrary countable fractional partitions. In particular the rank bound is
available on a minimizing sequence without any ordering assumption on its input. -/
theorem exists_ranked_minimizing_sequence (W : α × α → ℝ)
    (hw : ∀ᵐ p ∂μ.prod μ, W p ∈ Icc (0:ℝ) 1) :
    ∃ F : ℕ → FractionalPartition α μ,
      Tendsto (fun m => cost μ W (F m)) atTop (𝓝 (tau μ W)) ∧
      ∀ m i, (∫ x, (F m).f i x ∂μ) ≤ 1 / ((i:ℝ)+1) := by
  classical
  let S : Set ℝ := {c | ∃ f : FractionalPartition α μ, cost μ W f = c ∧
    ∀ i, (∫ x, f.f i x ∂μ) ≤ 1/((i:ℝ)+1)}
  have hS : S.Nonempty := ⟨_, dust μ, rfl, by intro i; simp [dust]; positivity⟩
  have hsub : S ⊆ Set.range (cost μ W) := by rintro _ ⟨f,rfl,_⟩; exact ⟨f,rfl⟩
  have hb := (cost_range_bddBelow W hw).mono hsub
  have he : sInf S = tau μ W := by
    apply le_antisymm
    · apply le_csInf (Set.range_nonempty_iff_nonempty.mpr ⟨dust μ⟩)
      rintro _ ⟨f,rfl⟩
      have ht := (f.summable_quad W hw).hasSum.tendsto_sum_nat
      have ht' : Tendsto (fun n => (∫ p, W p ∂μ.prod μ)/2 +
          (∑ i ∈ Finset.range n, quad μ W (f.f i))/2) atTop (𝓝 (cost μ W f)) :=
        tendsto_const_nhds.add (ht.div_const _)
      apply ge_of_tendsto' ht'
      intro n
      apply csInf_le hb
      exact ⟨_, sorted_partial_cost f W n (sortingPerm f n), sorted_rank f n⟩
    · apply le_csInf hS
      rintro _ ⟨f,rfl,_⟩
      exact tau_le_cost W hw f
  obtain ⟨u,_,hu,hs⟩ := exists_seq_tendsto_sInf hS hb
  choose F hc hf using hs
  exact ⟨F,by simpa only [hc,← he] using hu,hf⟩

end ClusterAnalysis
