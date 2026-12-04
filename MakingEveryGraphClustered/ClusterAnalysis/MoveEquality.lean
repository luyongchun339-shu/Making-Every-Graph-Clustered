import ClusterAnalysis.MoveIdentity

open Filter MeasureTheory Set
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem BMeas.marginal {β : Type*} [MeasurableSpace β] {f : β × α → ℝ} (h : BMeas f) :
    BMeas (fun x => ∫ y, f (x,y) ∂μ) := by
  obtain ⟨C,hC⟩ := h.bounded
  refine ⟨h.meas.stronglyMeasurable.integral_prod_right'.measurable,C,fun x => ?_⟩
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => f (x,y))
    (Eventually.of_forall (fun y => hC (x,y)))

variable (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
variable (b : α → Option ℕ) (hb : Measurable b)
include hm hw

theorem integral_hardDegree : (∫ x, hardDegree μ W b x ∂μ) = 2*cost μ W (hardPart μ b hb) := by
  have hK := BMeas.kernel hm hw
  have hC := BMeas.same (hb.comp measurable_fst) (hb.comp measurable_snd)
  have hi := (((BMeas.const 1).sub ((BMeas.const 2).mul hK)).mul hC).int (μ.prod μ)
  have h := integral_prod _ ((pairErr_bm W hm hw b hb).int (μ.prod μ))
  change (∫ p, pairErr W b p.1 p.2 ∂μ.prod μ) = (∫ x, hardDegree μ W b x ∂μ) at h
  rw [← h,cost_collision W hm (.of_forall hw)]
  simp only [hardPart_collision,pairErr,errorAt]
  rw [integral_add (f := W) (g := fun p => (1-2*W p)*sameLabel (b p.1) (b p.2)) (hK.int _) hi]
  ring

theorem hardDegree_variance :
    (∫ x, (hardDegree μ W b x - 2*cost μ W (hardPart μ b hb))^2 ∂μ) =
      (∫ x, (hardDegree μ W b x)^2 ∂μ) - 4*(cost μ W (hardPart μ b hb))^2 := by
  let t := cost μ W (hardPart μ b hb)
  let e := hardDegree μ W b
  have he : BMeas e := (pairErr_bm W hm hw b hb).marginal
  have hsq : Integrable (fun x => (e x)^2) μ := by simpa [pow_two] using (he.mul he).int μ
  have hmul : Integrable (fun x => (4*t)*e x) μ := (he.int _).const_mul _
  have h (x : α) : (e x-2*t)^2 = ((e x)^2 - (4*t)*e x) + 4*t^2 := by ring
  change (∫ x, (e x-2*t)^2 ∂μ) = (∫ x, (e x)^2 ∂μ) - 4*t^2
  simp_rw [h]
  rw [integral_add (f := fun x => (e x)^2 - (4*t)*e x) (hsq.sub hmul) (integrable_const _),
    integral_sub hsq hmul,integral_const_mul,integral_const]
  simp only [probReal_univ,one_smul]
  have hi : (∫ x, e x ∂μ) = 2*t := integral_hardDegree W hm hw b hb
  rw [hi]
  ring

theorem delta_nonneg_of_optimal (ho : cost μ W (hardPart μ b hb) = tau μ W) (op : GraphonOp) (v : α) :
    0 ≤ delta μ W hm hw b hb op v := by
  unfold delta
  rw [ho]
  exact sub_nonneg.mpr (tau_le_cost W (.of_forall hw) _)

variable (hs : ∀ x y, W (x,y) = W (y,x))

include hs in
theorem hard_optimal_bound (ho : cost μ W (hardPart μ b hb) = tau μ W) :
    (tau μ W)^2 ≤ q μ W := by
  have hn (op : GraphonOp) := integral_nonneg (μ := μ) (f := delta μ W hm hw b hb op) (delta_nonneg_of_optimal W hm hw b hb ho op)
  have hv := integral_nonneg (μ := μ) (f := fun x => (hardDegree μ W b x - 2*cost μ W (hardPart μ b hb))^2) (fun x => sq_nonneg (hardDegree μ W b x - 2*cost μ W (hardPart μ b hb)))
  rw [hardDegree_variance W hm hw b hb,ho] at hv
  linarith [graphon_counting_identity W hm hw hs b hb (μ := μ), hn .newBlock, hn .join, hn .split, hn .single]

include hs in
/-- Equality forces constant hard disagreement degrees and optimality of all
four fractional modifications at almost every pivot. -/
theorem hard_optimal_equality (ho : cost μ W (hardPart μ b hb) = tau μ W)
    (he : q μ W = (tau μ W)^2) :
    (∀ᵐ x ∂μ, hardDegree μ W b x = 2*tau μ W) ∧
    ∀ op, ∀ᵐ v ∂μ, delta μ W hm hw b hb op v = 0 := by
  let V (x : α) := (hardDegree μ W b x - 2*tau μ W)^2
  have hV : ∀ x, 0 ≤ V x := fun _ => sq_nonneg _
  have hvInt : Integrable V μ := by
    have h' : BMeas (fun x => hardDegree μ W b x-2*tau μ W) :=
      (pairErr_bm W hm hw b hb).marginal.sub (BMeas.const _)
    simpa [V,pow_two] using (h'.mul h').int μ
  have hv := hardDegree_variance W hm hw b hb (μ := μ)
  rw [ho] at hv
  change (∫ x,V x ∂μ) = _ at hv
  have hi := graphon_counting_identity W hm hw hs b hb (μ := μ)
  rw [he] at hi
  have hn (op : GraphonOp) := integral_nonneg (μ := μ) (f := delta μ W hm hw b hb op) (delta_nonneg_of_optimal W hm hw b hb ho op)
  have h0 := integral_nonneg (μ := μ) (f := V) hV
  have h1 := hn .newBlock
  have h2 := hn .join
  have h3 := hn .split
  have h4 := hn .single
  constructor
  · have hh := (integral_eq_zero_iff_of_nonneg (f := V) hV hvInt).mp (by linarith)
    filter_upwards [hh] with x hx
    change (hardDegree μ W b x - 2*tau μ W)^2 = 0 at hx
    nlinarith [sq_nonneg (hardDegree μ W b x - 2*tau μ W)]
  · intro op
    apply (integral_eq_zero_iff_of_nonneg (f := delta μ W hm hw b hb op) (delta_nonneg_of_optimal W hm hw b hb ho op)
      (delta_integrable W hm hw b hb op)).mp
    cases op <;> linarith

end ClusterAnalysis
