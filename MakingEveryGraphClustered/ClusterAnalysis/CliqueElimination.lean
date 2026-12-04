import ClusterAnalysis.CliqueAlgebra
import ClusterAnalysis.MoveEquality

open MeasureTheory Set Filter
noncomputable section
namespace ClusterAnalysis

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

private theorem rotate_ae {P : α × α × α → Prop} (h : ∀ᵐ p ∂μ.prod (μ.prod μ), P p) :
    ∀ᵐ p ∂μ.prod (μ.prod μ), P (triRotate p) := by
  let e : α × α × α ≃ᵐ α × α × α := MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc
  have hp : MeasurePreserving e (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
    (measurePreserving_prodAssoc μ μ μ).comp Measure.measurePreserving_swap
  exact hp.quasiMeasurePreserving.ae h

private theorem zero_move_int (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
    (b : α → Option ℕ) (hb : Measurable b) (op : GraphonOp) (hn : ∀ᵐ v ∂μ, delta μ W hm hw b hb op v=0) :
    (∫ p,moveTerm W b op p ∂μ.prod (μ.prod μ)) = 0 := by
  rw [integral_moveTerm W hm hw b hb op]
  have hh := integral_congr_ae hn
  simp at hh
  simp [hh]

private theorem err_nonnegative (a b : Option ℕ) (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) :
    0 ≤ errorAt a b p := by
  rcases same_binary a b with h|h <;> simp [errorAt,h] <;> linarith [hp.1,hp.2]

/-- For an optimal partition whose nondust fibers are cliques, neutrality of
splitting makes the gain from the join move equal to a nonpositive integral.
Its vanishing forces all the nondust fibers to have zero mass at positive
disagreement density. -/
theorem clique_elimination (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
    (hs : ∀ x y, W (x,y) = W (y,x)) (b : α → Option ℕ) (hb : Measurable b)
    (hc : ∀ i, ∀ᵐ p ∂μ.prod μ, b p.1 = some i → b p.2 = some i → W p = 1)
    (ho : cost μ W (hardPart μ b hb) = tau μ W) (he : q μ W = (tau μ W)^2)
    (ht : 0 < tau μ W) :
    (∀ᵐ p ∂μ.prod μ, sameLabel (b p.1) (b p.2) = 0) := by
  let ν := μ.prod (μ.prod μ)
  let K (p : α × α) := sameLabel (b p.1) (b p.2)
  let E (p : α × α) := pairErr W b p.1 p.2
  let A (p : α × α × α) := K (p.1,p.2.1) * E (p.1,p.2.2)
  let D (p : α × α × α) := K (p.1,p.2.2) * E (p.1,p.2.1)
  have hk : BMeas K := BMeas.same (hb.comp measurable_fst) (hb.comp measurable_snd)
  have hE : BMeas E := pairErr_bm W hm hw b hb
  have hA : BMeas A := (hk.comp (u := fun p : α × α × α => (p.1,p.2.1)) (by fun_prop)).mul
    (hE.comp (u := fun p : α × α × α => (p.1,p.2.2)) (by fun_prop))
  have hD : BMeas D := (hk.comp (u := fun p : α × α × α => (p.1,p.2.2)) (by fun_prop)).mul
    (hE.comp (u := fun p : α × α × α => (p.1,p.2.1)) (by fun_prop))
  have hKnon (p : α × α) : 0 ≤ K p := by
    rcases same_binary (b p.1) (b p.2) with h|h <;> simp [K,h]
  have hEnon (p : α × α) : 0 ≤ E p := err_nonnegative _ _ _ (hw p)
  have hAnon (p : α × α × α) : 0 ≤ A p := mul_nonneg (hKnon _) (hEnon _)
  have hDnon (p : α × α × α) : 0 ≤ D p := mul_nonneg (hKnon _) (hEnon _)
  have h2 : ∀ᵐ p ∂μ.prod μ, K p = 1 → W p = 1 := by
    filter_upwards [ae_all_iff.mpr hc] with p hp ha
    cases hx : b p.1 with
    | none => simp [K,hx] at ha
    | some i =>
      by_cases hy : b p.2 = some i
      · exact hp i hx hy
      · simp [K,hx,sameLabel,labelWeight,hy] at ha
  have h3 : ∀ᵐ p ∂ν, K p.2 = 1 → W p.2 = 1 := Measure.quasiMeasurePreserving_snd.ae h2
  have hsplit : ∀ᵐ p ∂ν, 0 ≤ moveTerm W b .split p := by
    filter_upwards [h3] with p hp
    exact split_nonneg_of_clique _ _ _ _ _ _ (hw _) (hw _) hp
  obtain ⟨hreg,hops⟩ := hard_optimal_equality W hm hw b hb hs ho he
  have hz (op : GraphonOp) := zero_move_int W hm hw b hb op (hops op)
  have hs0 := (integral_eq_zero_iff_of_nonneg_ae hsplit ((moveTerm_bm W hm hw b hb .split).int ν)).mp (hz .split)
  have hpair : ∀ᵐ p ∂ν, moveTerm W b .join p - moveTerm W b .newBlock p = -(A p+D p) := by
    filter_upwards [rotate_ae h3,rotate_ae (rotate_ae h3),rotate_ae hs0,rotate_ae (rotate_ae hs0)] with p hzx hxy hr1 hr2
    rcases p with ⟨v,x,y⟩
    change sameLabel (b y) (b v) = 1 → W (y,v) = 1 at hzx
    change sameLabel (b v) (b x) = 1 → W (v,x) = 1 at hxy
    change signedChange .split (b x) (b y) (b v) (W (x,y)) (W (x,v)) (W (y,v)) = 0 at hr1
    change signedChange .split (b y) (b v) (b x) (W (y,v)) (W (y,x)) (W (v,x)) = 0 at hr2
    simp only [hs x v,hs y v,hs y x,same_symm (b y) (b v)] at hzx hr1 hr2
    exact merge_gain _ _ _ _ _ _ (hw _) (hw _) (hw _) hxy hzx hr1 hr2
  have hsint := integral_congr_ae hpair
  rw [integral_sub ((moveTerm_bm W hm hw b hb .join).int _) ((moveTerm_bm W hm hw b hb .newBlock).int _),
    integral_neg,integral_add (hA.int _) (hD.int _),hz,hz] at hsint
  have hzero : (∫ p,A p ∂ν) = 0 := by
    linarith [integral_nonneg (μ := ν) (f := A) hAnon, integral_nonneg (μ := ν) (f := D) hDnon]
  have hAf : ∀ v, (∫ p, A (v,p) ∂μ.prod μ) = (∫ x, K (v,x) ∂μ)*hardDegree μ W b v := by
    intro v
    exact integral_prod_mul (μ := μ) (ν := μ) (fun x => K (v,x)) (pairErr W b v)
  rw [integral_prod _ (hA.int _)] at hzero
  simp only [hAf] at hzero
  have hreg' : (fun v => (∫ x,K (v,x) ∂μ)*hardDegree μ W b v) =ᵐ[μ]
      (fun v => (∫ x, K (v,x) ∂μ)*(2*tau μ W)) := hreg.mono fun v hv => by simp [hv]
  rw [integral_congr_ae hreg',integral_mul_const,←integral_prod _ (hk.int _)] at hzero
  apply (integral_eq_zero_iff_of_nonneg (f := K) hKnon (hk.int _)).mp
  rcases mul_eq_zero.mp hzero with h|h
  · exact h
  · linarith

theorem no_blocks_of_cliques (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
    (hs : ∀ x y, W (x,y) = W (y,x)) (b : α → Option ℕ) (hb : Measurable b)
    (hc : ∀ i, ∀ᵐ p ∂μ.prod μ, b p.1 = some i → b p.2 = some i → W p = 1)
    (ho : cost μ W (hardPart μ b hb) = tau μ W) (he : q μ W = (tau μ W)^2)
    (ht : 0 < tau μ W) :
    tau μ W = (∫ p,W p ∂μ.prod μ)/2 ∧ ∀ᵐ x ∂μ, degree μ W x = 2*tau μ W := by
  have hh := clique_elimination W hm hw hs b hb hc ho he ht
  constructor
  · rw [←ho,cost_collision W hm (.of_forall hw)]
    simp only [hardPart_collision]
    have heq : (fun p : α × α => (1-2*W p)*sameLabel (b p.1) (b p.2)) =ᵐ[μ.prod μ] 0 :=
      hh.mono fun p hp => by simp [hp]
    rw [integral_congr_ae heq]; simp
  · filter_upwards [(hard_optimal_equality W hm hw b hb hs ho he).1,Measure.ae_ae_of_ae_prod hh] with x hx hy
    rw [← hx]
    apply integral_congr_ae
    filter_upwards [hy] with y hy
    simp [pairErr,errorAt,hy]

end ClusterAnalysis
