import ClusterAnalysis.Pullback
import Mathlib.MeasureTheory.Constructions.UnitInterval

open MeasureTheory Set Filter
open scoped unitInterval BigOperators
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- Endpoints of the auxiliary intervals. Taking the positive part makes the
intervals disjoint even on the null set on which an input constraint may fail. -/
def prefixMass (f : FractionalPartition α μ) (n : ℕ) (x : α) :=
  ∑ j ∈ Finset.range n, max (f.f j x) 0

def liftedBlock (f : FractionalPartition α μ) (i : ℕ) : Set (α × I) :=
  {p | prefixMass f i p.1 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) < prefixMass f (i+1) p.1}

theorem measurableSet_liftedBlock (f : FractionalPartition α μ) (i : ℕ) :
    MeasurableSet (liftedBlock f i) := by
  have h (n : ℕ) : Measurable (prefixMass f n) := by
    unfold prefixMass
    exact Finset.measurable_fun_sum _ (fun j _ => (f.meas j).max measurable_const)
  exact (measurableSet_le ((h i).comp measurable_fst) (measurable_subtype_coe.comp measurable_snd)).inter
    (measurableSet_lt (measurable_subtype_coe.comp measurable_snd) ((h _).comp measurable_fst))

theorem disjoint_liftedBlock (f : FractionalPartition α μ) :
    Pairwise (fun i j => Disjoint (liftedBlock f i) (liftedBlock f j)) := by
  have mono (x : α) : Monotone (fun n => prefixMass f n x) :=
    fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => le_max_right _ _)
  intro i j hne
  apply Set.disjoint_left.mpr
  intro p hi hj
  change _ ∧ _ at hi hj
  rcases lt_or_gt_of_ne hne with h|h
  · exact (not_lt_of_ge ((mono p.1 h).trans hj.1)) hi.2
  · exact (not_lt_of_ge ((mono p.1 h).trans hi.1)) hj.2

def purified (f : FractionalPartition α μ) : FractionalPartition (α × I) (μ.prod volume) where
  f i := (liftedBlock f i).indicator (fun _ => 1)
  meas i := measurable_const.indicator (measurableSet_liftedBlock f i)
  nonneg i := .of_forall fun p => by simp [indicator]; split <;> norm_num
  sum_le N := by
    classical
    apply Eventually.of_forall
    intro p
    by_cases h : ∃ i, p ∈ liftedBlock f i
    · obtain ⟨i,hi⟩ := h
      have he (j : ℕ) : (liftedBlock f j).indicator (fun _ => (1:ℝ)) p =
          if j = i then 1 else 0 := by
        by_cases e : j = i
        · subst j; simp [hi]
        · have hno : p ∉ liftedBlock f j := fun hj =>
            Set.disjoint_left.mp (disjoint_liftedBlock f e) hj hi
          simp [hno,e]
      simp only [he]
      simp
      split <;> norm_num
    · simp only [not_exists] at h
      simp [h]

theorem integral_lifted_section (f : FractionalPartition α μ) (i : ℕ) :
    ∀ᵐ x ∂μ, (∫ t : I, (purified f).f i (x,t)) = f.f i x := by
  classical
  filter_upwards [ae_all_iff.mpr f.nonneg,ae_all_iff.mpr f.sum_le] with x h0 h1
  have hp (n : ℕ) : prefixMass f n x = ∑ j ∈ Finset.range n, f.f j x := by
    simp [prefixMass,h0]
  let a (n : ℕ) : I := ⟨prefixMass f n x,by
    rw [hp]; exact ⟨Finset.sum_nonneg (fun j _ => h0 j),h1 n⟩⟩
  have he : (fun t : I => (purified f).f i (x,t)) =
      (Ico (a i) (a (i+1))).indicator (fun _ : I => (1:ℝ)) := by
    funext t
    rfl
  rw [he,integral_indicator measurableSet_Ico,setIntegral_const,measureReal_def,unitInterval.volume_Ico]
  change (ENNReal.ofReal (prefixMass f (i+1) x - prefixMass f i x)).toReal • (1:ℝ) = _
  simp [hp,Finset.sum_range_succ,h0]

/-- Conditioning a purified partition on its first coordinate recovers
the original fractional assignment component by component. -/
theorem push_purified (f : FractionalPartition α μ) (i : ℕ) :
    ((purified f).push (measurePreserving_fst (μ := μ) (ν := (volume : Measure I)))).f i =ᵐ[μ] f.f i := by
  let hπ := measurePreserving_fst (μ := μ) (ν := (volume : Measure I))
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (((purified f).push hπ).integrable i) (f.integrable i)
  intro s hs _
  rw [FractionalPartition.setIntegral_push _ _ _ hs]
  have he : (Prod.fst ⁻¹' s : Set (α × I)) = s ×ˢ univ := by ext p; simp
  rw [he,setIntegral_prod _ ((purified f).integrable i).integrableOn]
  simp only [setIntegral_univ]
  exact integral_congr_ae (ae_restrict_of_ae (integral_lifted_section f i))

theorem cost_purified (W : α × α → ℝ) (hm : Measurable W) (f : FractionalPartition α μ) :
    cost (μ.prod (volume : Measure I)) (W ∘ Prod.map Prod.fst Prod.fst) (purified f) = cost μ W f := by
  rw [← cost_push (measurePreserving_fst (μ := μ) (ν := (volume : Measure I))) W hm (purified f)]
  exact cost_congr_parts W _ _ (push_purified f)

end ClusterAnalysis
