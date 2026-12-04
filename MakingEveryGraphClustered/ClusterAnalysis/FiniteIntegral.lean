import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

open Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace ClusterAnalysis.Transfer
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Integration over the fibers of a finite measurable label map. -/
theorem integrate_fibers (p : Ω → ι) (hp : Measurable p) (f : ι → ℝ) :
    (∫ x, f (p x) ∂μ) = ∑ i, μ.real (p ⁻¹' {i}) * f i := by
  classical
  let g : ι → Ω → ℝ := fun i => (p ⁻¹' {i}).indicator (fun _ => f i)
  have hg i : Integrable (g i) μ := (integrable_const _).indicator (hp (measurableSet_singleton _))
  have h (x : Ω) : ∑ i, g i x = f (p x) := by simp [g,Set.indicator_apply,eq_comm]
  calc
    _ = ∫ x, ∑ i, g i x ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun x => (h x).symm)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hg i)]
      apply Finset.sum_congr rfl
      intro i _
      simpa [g,smul_eq_mul] using (integral_indicator_const (μ:=μ) (f i) (hp (measurableSet_singleton i)))

theorem uniform_integral (p : Ω → Fin n) (hp : Measurable p)
    (hc : ∀ i, μ.real (p ⁻¹' {i}) = (n:ℝ)⁻¹) (f : Fin n → ℝ) :
    (∫ x, f (p x) ∂μ) = (n:ℝ)⁻¹ * ∑ i, f i := by
  rw [integrate_fibers p hp f,Finset.mul_sum]
  simp_rw [hc]

theorem uniform_rect (p : Ω → Fin n) (hp : Measurable p)
    (hc : ∀ i, μ.real (p ⁻¹' {i}) = (n:ℝ)⁻¹) (F : Fin n → Fin n → ℝ)
    (s t : Finset (Fin n)) :
    (∫ z in ((p ⁻¹' (s:Set (Fin n))) ×ˢ (p ⁻¹' (t:Set (Fin n)))), F (p z.1) (p z.2) ∂(μ.prod μ)) =
      ((n:ℝ)⁻¹)^2 * ∑ i ∈ s, ∑ j ∈ t, F i j := by
  classical
  let g : Fin n × Fin n → ℝ := fun a => if a.1 ∈ s ∧ a.2 ∈ t then F a.1 a.2 else 0
  let P := fun z : Ω × Ω => (p z.1, p z.2)
  have hP : Measurable P := (hp.comp measurable_fst).prodMk (hp.comp measurable_snd)
  have hs : MeasurableSet ((p ⁻¹' (s:Set (Fin n))) ×ˢ (p ⁻¹' (t:Set (Fin n)))) :=
    (hp s.measurableSet).prod (hp t.measurableSet)
  rw [← integral_indicator hs]
  have hfun : ((p ⁻¹' (s:Set (Fin n))) ×ˢ (p ⁻¹' (t:Set (Fin n)))).indicator (fun z => F (p z.1) (p z.2)) = fun z => g (P z) := by
    funext z; simp [Set.indicator_apply,g,P]
  rw [hfun]
  rw [integrate_fibers P hP g, Fintype.sum_prod_type]
  have hf (i j : Fin n) : P ⁻¹' {(i,j)} = (p ⁻¹' {i}) ×ˢ (p ⁻¹' {j}) := by ext z; simp [P]
  simp_rw [hf,measureReal_prod_prod,hc]
  simp only [g, pow_two, Finset.mul_sum, mul_ite, mul_zero]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ s)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hzero : (∑ i ∈ Finset.univ.filter (fun i => i ∉ s), ∑ j : Fin n, if i ∈ s ∧ j ∈ t then (n:ℝ)⁻¹*(n:ℝ)⁻¹*F i j else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i hi; simp [(Finset.mem_filter.mp hi).2]
  rw [hzero,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  simp [hi]

theorem fiber_rect (p : Ω → ι) (hp : Measurable p) (F : ι → ι → ℝ) (s t : Finset ι) :
    (∫ z in ((p ⁻¹' (s:Set ι)) ×ˢ (p ⁻¹' (t:Set ι))), F (p z.1) (p z.2) ∂(μ.prod μ)) =
      ∑ i ∈ s, μ.real (p ⁻¹' {i}) * ∑ j ∈ t, μ.real (p ⁻¹' {j}) * F i j := by
  classical
  let h : ι × ι → ℝ := fun a => if a.1 ∈ s ∧ a.2 ∈ t then F a.1 a.2 else 0
  let P := fun z : Ω × Ω => (p z.1,p z.2)
  have hP : Measurable P := (hp.comp measurable_fst).prodMk (hp.comp measurable_snd)
  have hs : MeasurableSet ((p ⁻¹' (s:Set ι)) ×ˢ (p ⁻¹' (t:Set ι))) :=
    (hp s.measurableSet).prod (hp t.measurableSet)
  rw [← integral_indicator hs]
  have he : ((p ⁻¹' (s:Set ι)) ×ˢ (p ⁻¹' (t:Set ι))).indicator (fun z => F (p z.1) (p z.2)) = fun z => h (P z) := by
    funext z; simp [Set.indicator_apply,h,P]
  rw [he,integrate_fibers P hP h,Fintype.sum_prod_type]
  have hf (i j : ι) : P ⁻¹' {(i,j)} = (p ⁻¹' {i}) ×ˢ (p ⁻¹' {j}) := by ext z; simp [P]
  simp_rw [hf,measureReal_prod_prod]
  simp only [h,mul_ite,mul_zero,mul_assoc]
  rw [←Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ s)]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  have hz : (∑ i ∈ Finset.univ.filter (fun i => i ∉ s), ∑ j : ι,
      if i ∈ s ∧ j ∈ t then μ.real (p ⁻¹' {i})*(μ.real (p ⁻¹' {j})*F i j) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i hi; simp [(Finset.mem_filter.mp hi).2]
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  simp [hi,Finset.mul_sum]

/-- Mass of a union of fibers. -/
theorem fiber_mass (p : Ω → ι) (hp : Measurable p) (s : Finset ι) :
    μ.real (p ⁻¹' (s:Set ι)) = ∑ i ∈ s, μ.real (p ⁻¹' {i}) := by
  classical
  have h := integrate_fibers (μ:=μ) p hp (fun i => if i ∈ s then (1:ℝ) else 0)
  have eq : (fun x => if p x ∈ s then (1:ℝ) else 0) = (p ⁻¹' (s:Set ι)).indicator (fun _ => (1:ℝ)) := by
    funext x; simp [Set.indicator_apply]
  rw [eq,integral_indicator_const _ (hp s.measurableSet)] at h
  simpa [smul_eq_mul,mul_ite] using h

end ClusterAnalysis.Transfer
