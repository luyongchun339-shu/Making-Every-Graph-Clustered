import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! The diagonal bound for the rows of a measurable graphon. -/
open MeasureTheory Set Filter TopologicalSpace
open scoped RealInnerProductSpace Topology

namespace ClusterAnalysis

private theorem measurable_of_ball_preimages {α H : Type*} [MeasurableSpace α]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {f : α → H} (h : ∀ z r, MeasurableSet (f ⁻¹' Metric.ball z r)) : Measurable f := by
  classical
  apply measurable_of_isOpen
  intro U ho
  choose r hr hsub using fun x : U => Metric.isOpen_iff.mp ho (x : H) x.property
  let A (i : U) := Metric.ball i.val (r i)
  have heq : (⋃ i, A i) = U := by
    apply le_antisymm (iUnion_subset fun i => hsub i)
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨T,ht,he⟩ := TopologicalSpace.isOpen_iUnion_countable A (fun _ => Metric.isOpen_ball)
  rw [← heq, ← he]
  simp only [preimage_iUnion]
  exact MeasurableSet.biUnion ht fun x _ => h _ _

/-- The support of the law of a Hilbert-valued random variable sees every
closed halfspace of full probability. Applying this fact to each sampled
row upgrades an a.e. pair bound to an a.e. diagonal bound. -/
theorem diagonal_inner_bound {α H : Type*} [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {F : α → H}
    (hf : Measurable F) (c : ℝ)
    (hpair : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ⟪F x,F y⟫ ≤ c) :
    ∀ᵐ x ∂μ, ⟪F x,F x⟫ ≤ c := by
  let ρ := μ.map F
  have hc : ∀ᵐ x ∂μ, F x ∈ ρ.support := by
    apply ((ae_map_iff hf.aemeasurable ρ.isClosed_support.measurableSet).mp)
    exact ρ.support_mem_ae
  filter_upwards [hc,hpair] with x hx hxy
  let C : Set H := {z | ⟪F x,z⟫ ≤ c}
  have hclosed : IsClosed C := isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hprob : C ∈ ae ρ :=
    (mem_ae_map_iff hf.aemeasurable hclosed.measurableSet).mpr hxy
  exact (Measure.support_subset_of_isClosed hclosed hprob) hx

/-- Lemma 4 (rows), on every countably generated probability space.
The L²-valued section map is proved measurable from the joint kernel
and the distance formula in real Hilbert space. -/
theorem diagonal_codegree_bound {α : Type*} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]
    (μ : Measure α) [IsProbabilityMeasure μ] (W : α × α → ℝ)
    (hw : Measurable W) (bounds : ∀ p, W p ∈ Icc 0 1)
    (c : ℝ) (hpair : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, (∫ z, W (x,z)*W (y,z) ∂μ) ≤ c) :
    ∀ᵐ x ∂μ, (∫ z, W (x,z)^2 ∂μ) ≤ c := by
  classical
  let H : Type _ := Lp ℝ 2 μ
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  letI : SecondCountableTopology H := by change SecondCountableTopology (Lp ℝ 2 μ); infer_instance
  have hm (x : α) : MemLp (fun y => W (x,y)) 2 μ := by
    apply MemLp.of_bound (hw.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    exact .of_forall fun y => by change ‖W (x,y)‖ ≤ 1; rw [Real.norm_eq_abs, abs_of_nonneg (bounds _).1]; exact (bounds _).2
  let R (x : α) : H := (hm x).toLp _
  have hR (x : α) : R x =ᵐ[μ] (fun y => W (x,y)) := (hm x).coeFn_toLp
  have hinner (x y : α) : ⟪R x,R y⟫ = ∫ z, W (x,z)*W (y,z) ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hR x,hR y] with z hx hy
    simp [hx,hy,mul_comm]
  have hdiag : Measurable (fun x => ⟪R x,R x⟫) := by
    simp_rw [hinner]
    exact (hw.mul hw).stronglyMeasurable.integral_prod_right'.measurable
  have hdot (g : H) : Measurable (fun x => ⟪R x,g⟫) := by
    have he (x : α) : ⟪R x,g⟫ = ∫ z, W (x,z)*g z ∂μ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hR x] with z hz
      simp [hz,mul_comm]
    simp_rw [he]
    exact (hw.mul ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hmeas : Measurable R := by
    apply measurable_of_ball_preimages
    intro g r
    by_cases hr : 0 < r
    · have hsq : Measurable (fun x => ⟪R x,R x⟫ - 2*⟪R x,g⟫ + ‖g‖^2) :=
        (hdiag.sub ((measurable_const).mul (hdot g))).add measurable_const
      have he : R ⁻¹' Metric.ball g r = {x | ⟪R x,R x⟫ - 2*⟪R x,g⟫ + ‖g‖^2 < r^2} := by
        ext x
        simp only [mem_preimage,Metric.mem_ball,mem_setOf_eq,dist_eq_norm]
        rw [real_inner_self_eq_norm_sq (R x), ← norm_sub_sq_real (R x) g]
        constructor <;> intro h <;> nlinarith [norm_nonneg (R x-g)]
      rw [he]
      exact measurableSet_lt hsq measurable_const
    · simp [Metric.ball_eq_empty.mpr (le_of_not_gt hr)]
  have hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ⟪R x,R y⟫ ≤ c := by simpa only [hinner] using hpair
  have hd := diagonal_inner_bound μ hmeas c hp
  simpa only [hinner,pow_two] using hd

end ClusterAnalysis
