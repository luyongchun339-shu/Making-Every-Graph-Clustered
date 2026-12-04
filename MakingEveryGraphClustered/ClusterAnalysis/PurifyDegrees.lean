import ClusterAnalysis.PurifyLabel
import ClusterAnalysis.MoveIdentity

open MeasureTheory Set Filter Topology
open scoped unitInterval BigOperators ENNReal
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

def fracError (μ : Measure α) (W : α × α → ℝ) (f : FractionalPartition α μ) :
    Option ℕ → α → ℝ
  | none => degree μ W
  | some i => fun x => ∫ y, W (x,y) + (1-2*W (x,y))*f.f i y ∂μ

def labelMass (f : FractionalPartition α μ) : Option ℕ → α → ℝ
  | none => fun x => 1-∑' i, f.f i x
  | some i => f.f i

theorem purified_hardPart (f : FractionalPartition α μ) :
    hardPart (μ.prod volume) (liftedLabel f) (measurable_liftedLabel f) = purified f := by
  have hext {a b : FractionalPartition (α × I) (μ.prod volume)}
      (h : a.f = b.f) : a = b := by cases a; cases b; congr
  apply hext
  funext i p
  simpa [hardPart,mixPart] using (purified_weight f i p).symm

theorem lifted_degree (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
    (f : FractionalPartition α μ) (p : α × I) :
    hardDegree (μ.prod volume) (W ∘ Prod.map Prod.fst Prod.fst) (liftedLabel f) p =
      fracError μ W f (liftedLabel f p) p.1 := by
  let u := liftedLabel f p
  let a (z : α × I) := W (p.1,z.1)
  have ha : BMeas a := (BMeas.kernel hm hw).comp (measurable_const.prodMk measurable_fst)
  have hb := BMeas.same (measurable_const (a := u)) (measurable_liftedLabel f)
  have he : BMeas (fun z : α × I => errorAt u (liftedLabel f z) (a z)) := by
    unfold errorAt
    bmSolve
  change (∫ z, errorAt u (liftedLabel f z) (a z) ∂μ.prod volume) = fracError μ W f u p.1
  rw [integral_prod _ (he.int _)]
  cases hu : u with
  | none => simp [errorAt,sameLabel,a,fracError,degree]
  | some i =>
    apply integral_congr_ae
    filter_upwards [integral_lifted_section f i] with y hy
    have hm' : Integrable (fun t : I => (purified f).f i (y,t)) volume := by
      change Integrable (fun t : I => (liftedBlock f i).indicator (fun _ => (1:ℝ)) (y,t)) _
      apply (integrable_const (1:ℝ)).mono'
      · exact ((purified f).meas i |>.comp measurable_prodMk_left).aestronglyMeasurable
      · apply Eventually.of_forall
        intro t; simp [indicator]; split <;> norm_num
    simp only [errorAt,sameLabel,← purified_weight,a]
    rw [integral_add (integrable_const _) (hm'.const_mul _),integral_const_mul,hy]
    simp [fracError]

theorem lifted_degree_transfer (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
    (f : FractionalPartition α μ) (d : ℝ)
    (he : ∀ᵐ p ∂μ.prod (volume : Measure I),
      hardDegree (μ.prod volume) (W ∘ Prod.map Prod.fst Prod.fst) (liftedLabel f) p = d)
    (i : Option ℕ) : ∀ᵐ x ∂μ, 0 < labelMass f i x → fracError μ W f i x = d := by
  classical
  have hh := Measure.ae_ae_of_ae_prod he
  have hl : ∀ᵐ x ∂μ, ∀ᵐ t : I, fracError μ W f (liftedLabel f (x,t)) x = d := by
    filter_upwards [hh] with x hx
    filter_upwards [hx] with t ht using (lifted_degree W hm hw f (x,t)).symm.trans ht
  cases i with
  | some j =>
    filter_upwards [hl,integral_lifted_section f j] with x hx hsect
    intro hp
    by_contra hne
    have hz : (fun t : I => (purified f).f j (x,t)) =ᵐ[volume] (fun _ => 0) := by
      filter_upwards [hx] with t ht
      have hn : liftedLabel f (x,t) ≠ some j := fun e => hne (e ▸ ht)
      simp [purified_weight,labelWeight,hn]
    rw [integral_congr_ae hz,integral_zero] at hsect
    exact (ne_of_gt hp) hsect.symm
  | none =>
    filter_upwards [hl,ae_all_iff.mpr f.nonneg,ae_all_iff.mpr f.sum_le] with x hx hn hs
    intro hp
    change 0 < 1-∑' j, f.f j x at hp
    let S := ∑' j, f.f j x
    have hS : S < 1 := by dsimp [S]; linarith
    let b : I := ⟨S,tsum_nonneg hn,hS.le⟩
    have hsum := summable_of_sum_range_le hn hs
    have hle (j : ℕ) : prefixMass f (j+1) x ≤ S := by
      simp only [prefixMass, max_eq_left (hn _)]
      exact hsum.sum_le_tsum _ (fun a _ => hn a)
    have hnone (t : I) (ht : t ∈ Ioo b 1) : liftedLabel f (x,t) = none := by
      cases h : liftedLabel f (x,t) with
      | none => rfl
      | some j =>
        obtain ⟨_,h'⟩ := (liftedLabel_some f (x,t) j).mp h
        exact False.elim ((not_lt_of_ge ((hle j).trans ht.1.le)) h')
    by_contra hne
    have hbad : ∀ᵐ t : I, t ∉ Ioo b 1 := by
      filter_upwards [hx] with t ht hmem
      rw [hnone t hmem] at ht
      exact hne ht
    have hzero : (volume : Measure I) (Ioo b 1) = 0 := measure_eq_zero_iff_ae_notMem.mpr hbad
    rw [unitInterval.volume_Ioo,ENNReal.ofReal_eq_zero] at hzero
    change (1:ℝ)-S ≤ 0 at hzero
    linarith

end ClusterAnalysis
