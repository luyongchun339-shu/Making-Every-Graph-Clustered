import ClusterAnalysis.MoveAlgebra

open MeasureTheory Set Filter
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- Joint measurability and a uniform bound for the finite polynomial
expressions integrated over two or three sampled points. -/
structure BMeas {β : Type*} [MeasurableSpace β] (f : β → ℝ) : Prop where
  meas : Measurable f
  bounded : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

namespace BMeas
variable {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
variable {f g : β → ℝ}
theorem const (c : ℝ) : BMeas (fun _ : β => c) := ⟨measurable_const,‖c‖,fun _ => le_rfl⟩
theorem comp (h : BMeas f) {u : γ → β} (hu : Measurable u) : BMeas (fun x => f (u x)) :=
  ⟨h.meas.comp hu,let ⟨c,hc⟩ := h.bounded; ⟨c,fun _ => hc _⟩⟩
theorem add (h : BMeas f) (h' : BMeas g) : BMeas (fun x => f x+g x) := by
  obtain ⟨c,hc⟩ := h.bounded
  obtain ⟨d,hd⟩ := h'.bounded
  exact ⟨h.meas.add h'.meas, c+d,fun x => (norm_add_le ..).trans (add_le_add (hc x) (hd x))⟩
theorem sub (h : BMeas f) (h' : BMeas g) : BMeas (fun x => f x-g x) := by
  obtain ⟨c,hc⟩ := h.bounded
  obtain ⟨d,hd⟩ := h'.bounded
  exact ⟨h.meas.sub h'.meas, c+d,fun x => (norm_sub_le ..).trans (add_le_add (hc x) (hd x))⟩
theorem mul (h : BMeas f) (h' : BMeas g) : BMeas (fun x => f x*g x) := by
  obtain ⟨c,hc⟩ := h.bounded
  obtain ⟨d,hd⟩ := h'.bounded
  refine ⟨h.meas.mul h'.meas,c*d,fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hc x) (hd x) (norm_nonneg _) ((norm_nonneg _).trans (hc x))
theorem int (h : BMeas f) (ν : Measure β) [IsFiniteMeasure ν] : Integrable f ν :=
  let ⟨c,hc⟩ := h.bounded
  memLp_one_iff_integrable.mp (MemLp.of_bound h.meas.aestronglyMeasurable c (Eventually.of_forall hc))
theorem slice {f' : β × γ → ℝ} (h : BMeas f') (x : β) : BMeas (fun y : γ => f' (x,y)) :=
  h.comp measurable_prodMk_left
theorem kernel {W : γ → ℝ} (hm : Measurable W) (hb : ∀ x, W x ∈ Icc (0:ℝ) 1) : BMeas W :=
  ⟨hm,1,fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hb x).1] using (hb x).2⟩
theorem same {a b : β → Option ℕ} (ha : Measurable a) (hb : Measurable b) :
    BMeas (fun x => sameLabel (a x) (b x)) := by
  refine ⟨(measurable_of_countable (fun p : Option ℕ × Option ℕ => sameLabel p.1 p.2)).comp (ha.prodMk hb),1,?_⟩
  intro x
  cases h : a x with
  | none => simp [sameLabel]
  | some i => by_cases e : b x = some i <;> simp [sameLabel,labelWeight,e]
end BMeas

syntax "bmSolve" : tactic
macro_rules | `(tactic| bmSolve) => `(tactic| first
  | assumption | apply BMeas.const
  | (apply BMeas.add <;> bmSolve) | (apply BMeas.sub <;> bmSolve)
  | (apply BMeas.mul <;> bmSolve)
  | (apply BMeas.same <;> first | assumption | fun_prop))

theorem same_symm (a b : Option ℕ) : sameLabel a b = sameLabel b a := by
  cases a <;> cases b <;> simp [sameLabel,labelWeight,eq_comm]

theorem BMeas.moveCollision' {β : Type*} [MeasurableSpace β]
    (op : GraphonOp) {a b c : β → Option ℕ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    {p q : β → ℝ} (hp : BMeas p) (hq : BMeas q) :
    BMeas (fun x => moveCollision op (a x) (b x) (c x) (p x) (q x)) := by
  have hn (t : β → Option ℕ) (ht : Measurable t) : Measurable (fun x => noLabel op (a x) (t x)) :=
    (measurable_of_countable (fun z : Option ℕ × Option ℕ => noLabel op z.1 z.2)).comp (ha.prodMk ht)
  have hy (t : β → Option ℕ) (ht : Measurable t) : Measurable (fun x => yesLabel op (a x) (t x)) :=
    (measurable_of_countable (fun z : Option ℕ × Option ℕ => yesLabel op z.1 z.2)).comp (ha.prodMk ht)
  have := hn b hb
  have := hn c hc
  have := hy b hb
  have := hy c hc
  unfold moveCollision mixCollision
  bmSolve

theorem BMeas.signedChange' {β : Type*} [MeasurableSpace β]
    (op : GraphonOp) {a b c : β → Option ℕ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    {p q r : β → ℝ} (hp : BMeas p) (hq : BMeas q) (hr : BMeas r) :
    BMeas (fun x => signedChange op (a x) (b x) (c x) (p x) (q x) (r x)) := by
  have hn (t : β → Option ℕ) (ht : Measurable t) : Measurable (fun x => noLabel op (a x) (t x)) :=
    (measurable_of_countable (fun z : Option ℕ × Option ℕ => noLabel op z.1 z.2)).comp (ha.prodMk ht)
  have hy (t : β → Option ℕ) (ht : Measurable t) : Measurable (fun x => yesLabel op (a x) (t x)) :=
    (measurable_of_countable (fun z : Option ℕ × Option ℕ => yesLabel op z.1 z.2)).comp (ha.prodMk ht)
  have := hn b hb
  have := hn c hc
  have := hy b hb
  have := hy c hc
  unfold signedChange moveCollision mixCollision
  bmSolve

def triRotate (p : α × α × α) : α × α × α := (p.2.1,p.2.2,p.1)

private theorem rotation (μ : Measure α) [IsProbabilityMeasure μ] (F : α × α × α → ℝ) :
    (∫ p, F (triRotate p) ∂μ.prod (μ.prod μ)) = ∫ p, F p ∂μ.prod (μ.prod μ) := by
  let e : α × α × α ≃ᵐ α × α × α := MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc
  have h : MeasurePreserving e (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
    (measurePreserving_prodAssoc μ μ μ).comp Measure.measurePreserving_swap
  exact h.integral_comp' F

theorem cyclicInt (μ : Measure α) [IsProbabilityMeasure μ] (F : α × α × α → ℝ) (hF : BMeas F) :
    (∫ p, F p + F (triRotate p) + F (triRotate (triRotate p)) ∂μ.prod (μ.prod μ)) =
      3 * ∫ p, F p ∂μ.prod (μ.prod μ) := by
  have hr : Measurable (triRotate (α := α)) := by unfold triRotate; fun_prop
  have hR := hF.comp hr
  rw [integral_add ((hF.add hR).int _) ((hR.comp hr).int _), integral_add (hF.int _) (hR.int _)]
  have h₁ := rotation μ F
  have h₂ := rotation μ (fun p => F (triRotate p))
  change (∫ p, F (triRotate (triRotate p)) ∂μ.prod (μ.prod μ)) = _ at h₂
  linarith

end ClusterAnalysis
