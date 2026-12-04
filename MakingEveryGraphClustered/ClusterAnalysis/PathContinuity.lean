import ClusterAnalysis.CutContinuity
import ClusterAnalysis.MoveIntegration

open MeasureTheory Set Filter Topology
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

private def triangleTerm (A B C : α × α → ℝ) (p : α × α × α) :=
  A (p.2.1,p.2.2)*B (p.2.2,p.1)*C (p.1,p.2.1)
private def triangle (μ : Measure α) (A B C : α × α → ℝ) : ℝ :=
  ∫ p, triangleTerm A B C p ∂μ.prod (μ.prod μ)

private theorem tri_bdd {A B C : α × α → ℝ} (a : BddMeas A) (b : BddMeas B) (c : BddMeas C) :
    BddMeas (triangleTerm A B C) :=
  ((a.comp measurable_snd).mul (b.comp (measurable_snd.snd.prodMk measurable_fst))).mul
    (c.comp (measurable_fst.prodMk measurable_snd.fst))

private theorem tri_cyc (A B C : α × α → ℝ) :
    triangle μ A B C = triangle μ B C A := by
  let e : α × α × α ≃ᵐ α × α × α := MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
    (measurePreserving_prodAssoc μ μ μ).comp Measure.measurePreserving_swap
  unfold triangle
  rw [← he.integral_comp' (triangleTerm B C A)]
  apply integral_congr_ae
  refine .of_forall (fun p => ?_)
  change A (p.2.1,p.2.2)*B (p.2.2,p.1)*C (p.1,p.2.1) = B (p.2.2,p.1)*C (p.1,p.2.1)*A (p.2.1,p.2.2)
  ring

private theorem tri_sub {A D B C : α × α → ℝ}
    (a : BddMeas A) (d : BddMeas D) (b : BddMeas B) (c : BddMeas C) :
    triangle μ A B C - triangle μ D B C = triangle μ (A-D) B C := by
  unfold triangle
  rw [← integral_sub ((tri_bdd a b c).integrable _) ((tri_bdd d b c).integrable _)]
  exact integral_congr_ae (.of_forall (fun p => by dsimp [triangleTerm]; ring))

private theorem tri_diff_le (U W : Graphon α μ) {B C : α × α → ℝ} (bm : Measurable B)
    (cm : Measurable C) (hb : ∀ p, B p ∈ Icc 0 1) (hc : ∀ p, C p ∈ Icc 0 1) :
    |triangle μ (repr U-repr W) B C| ≤ Graphon.cutNormDiff U W := by
  have ha := (BddMeas.ofUnit (measurable_repr U) (repr_unit U)).sub
    (BddMeas.ofUnit (measurable_repr W) (repr_unit W))
  have hi := (tri_bdd ha (BddMeas.ofUnit bm hb) (BddMeas.ofUnit cm hc)).integrable (μ.prod (μ.prod μ))
  unfold triangle
  erw [integral_prod _ hi,← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := Graphon.cutNormDiff U W)
    (f := fun x => ∫ p, triangleTerm (repr U-repr W) B C (x,p) ∂μ.prod μ) ?_
  · simpa [Pi.sub_def] using h
  · apply Eventually.of_forall
    intro x
    have h := unit_test_le U W (f := fun y => C (x,y)) (g := fun z => B (z,x))
      (cm.comp measurable_prodMk_left) (bm.comp measurable_prodMk_right) (fun y => hc _) (fun z => hb _)
    rw [Real.norm_eq_abs]
    convert h using 2
    apply integral_congr_ae
    exact .of_forall (fun p => by dsimp [triangleTerm,evalPair]; ring)

private def complK (W : Graphon α μ) (p : α × α) := 1-repr W p
private theorem cmeas (W : Graphon α μ) : Measurable (complK W) := measurable_const.sub (measurable_repr W)
private theorem cunit (W : Graphon α μ) (p : α × α) : complK W p ∈ Icc 0 1 := by
  dsimp [complK]; constructor <;> linarith [(repr_unit W p).1,(repr_unit W p).2]

private theorem q_triangle (W : Graphon α μ) :
    2*graphonQ W = triangle μ (complK W) (repr W) (repr W) := by
  unfold graphonQ
  rw [← q_congr_kernel (repr_ae W)]
  have k := BddMeas.ofUnit (measurable_repr W) (repr_unit W)
  have t := tri_bdd (BddMeas.ofUnit (cmeas W) (cunit W)) k k
  unfold triangle q
  rw [integral_prod _ (t.integrable _)]
  have inner (x : α) : Integrable (fun p : α×α => triangleTerm (complK W) (repr W) (repr W) (x,p)) (μ.prod μ) :=
    (t.comp measurable_prodMk_left).integrable _
  simp_rw [integral_prod _ (inner _)]
  ring_nf
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  apply integral_congr_ae
  exact .of_forall (fun z => by dsimp [triangleTerm,complK]; rw [repr_symm W z x]; ring)

theorem q_cutNorm_lipschitz (U W : Graphon α μ) :
    |graphonQ U - graphonQ W| ≤ (3/2)*Graphon.cutNormDiff U W := by
  have b (A : Graphon α μ) := BddMeas.ofUnit (measurable_repr A) (repr_unit A)
  have c (A : Graphon α μ) := BddMeas.ofUnit (cmeas A) (cunit A)
  have h₁ := tri_diff_le W U (measurable_repr U) (measurable_repr U) (repr_unit U) (repr_unit U)
  have h₂ := tri_diff_le U W (measurable_repr U) (cmeas W) (repr_unit U) (cunit W)
  have h₃ := tri_diff_le U W (cmeas W) (measurable_repr W) (cunit W) (repr_unit W)
  rw [Graphon.cutNormDiff_symm W U] at h₁
  have he : complK U-complK W = repr W-repr U := by funext p; dsimp [complK]; ring
  rw [← he,← tri_sub (c U) (c W) (b U) (b U)] at h₁
  rw [← tri_sub (b U) (b W) (b U) (c W),
      ← tri_cyc (complK W) (repr U) (repr U),← tri_cyc (complK W) (repr W) (repr U)] at h₂
  rw [← tri_sub (b U) (b W) (c W) (b W),
      tri_cyc (repr U) (complK W) (repr W),tri_cyc (repr W) (complK W) (repr W)] at h₃
  have a₁ := abs_le.mp h₁
  have a₂ := abs_le.mp h₂
  have a₃ := abs_le.mp h₃
  have u := q_triangle U
  have w := q_triangle W
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Telescoping the three factors in the induced density also proves the
slightly stronger constant 3/2, since the complementary edge takes values in [0,1]. -/
theorem q_cutDistance_lipschitz (U W : Graphon α μ) :
    |graphonQ U - graphonQ W| ≤ (3/2)*Graphon.cutDistance U W := by
  have h : |graphonQ U-graphonQ W|/(3/2) ≤ Graphon.cutDistance U W := by
    apply le_csInf (Graphon.cutDistance_set_nonempty U W)
    rintro _ ⟨φ,ψ,hφ,hψ,rfl⟩
    have ht := q_cutNorm_lipschitz (Graphon.pullback U φ hφ) (Graphon.pullback W ψ hψ)
    rw [graphonQ_pullback,graphonQ_pullback] at ht
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<3/2)).mpr
    linarith
  linarith

theorem manuscript_q_continuity (U W : Graphon α μ) :
    |graphonQ U - graphonQ W| ≤ (5/2)*Graphon.cutDistance U W := by
  linarith [q_cutDistance_lipschitz U W,Graphon.cutDistance_nonneg U W]

end ClusterAnalysis
