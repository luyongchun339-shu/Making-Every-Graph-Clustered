import ClusterAnalysis.Purify
import ClusterAnalysis.Moves
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

open Classical in
def liftedLabel (f : FractionalPartition α μ) (p : α × I) : Option ℕ :=
  if h : ∃ i, p ∈ liftedBlock f i then some h.choose else none

theorem liftedLabel_some (f : FractionalPartition α μ) (p : α × I) (i : ℕ) :
    liftedLabel f p = some i ↔ p ∈ liftedBlock f i := by
  classical
  unfold liftedLabel
  split
  next h =>
    simp only [Option.some_inj]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro hi
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_liftedBlock f hne) h.choose_spec hi
  next h => simpa using (show p ∉ liftedBlock f i from fun hi => h ⟨i,hi⟩)

theorem measurable_liftedLabel (f : FractionalPartition α μ) : Measurable (liftedLabel f) := by
  apply measurable_to_countable'
  intro t
  cases t with
  | some i =>
    simpa [preimage, liftedLabel_some] using measurableSet_liftedBlock f i
  | none =>
    have he : (liftedLabel f) ⁻¹' {none} = (⋃ i, liftedBlock f i)ᶜ := by
      ext p
      cases ht : liftedLabel f p with
      | none => simp [ht,← liftedLabel_some]
      | some i => simp [ht,← liftedLabel_some]
    rw [he]
    exact (MeasurableSet.iUnion (measurableSet_liftedBlock f)).compl

theorem purified_weight (f : FractionalPartition α μ) (i : ℕ) (p : α × I) :
    (purified f).f i p = labelWeight (liftedLabel f p) i := by
  classical
  change (if p ∈ liftedBlock f i then (1:ℝ) else 0) = if liftedLabel f p = some i then 1 else 0
  by_cases h : p ∈ liftedBlock f i
  · simp [h,(liftedLabel_some f p i).mpr h]
  · simp [h,mt (liftedLabel_some f p i).mp h]

end ClusterAnalysis
