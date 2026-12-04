import ClusterAnalysis.MoveIntegration

open Filter MeasureTheory Set
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

def pairErr (W : α × α → ℝ) (b : α → Option ℕ) (x y : α) := errorAt (b x) (b y) (W (x,y))

def hardDegree (μ : Measure α) (W : α × α → ℝ) (b : α → Option ℕ) (x : α) :=
  ∫ y, pairErr W b x y ∂μ

def delta (μ : Measure α) (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
    (b : α → Option ℕ) (hb : Measurable b) (op : GraphonOp) (v : α) :=
  cost μ W (movePart μ b hb v op W hm (fun y => hw (v,y))) - cost μ W (hardPart μ b hb)

def moveTerm (W : α × α → ℝ) (b : α → Option ℕ) (op : GraphonOp) (p : α × α × α) :=
  signedChange op (b p.1) (b p.2.1) (b p.2.2) (W (p.1,p.2.1)) (W (p.1,p.2.2)) (W (p.2.1,p.2.2))

theorem moveTerm_bm (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
    (b : α → Option ℕ) (hb : Measurable b) (op : GraphonOp) : BMeas (moveTerm W b op) := by
  apply BMeas.signedChange' op
  all_goals first | fun_prop | (apply (BMeas.kernel hm hw).comp; fun_prop)

/-- At one pivot, integrate the signed change of the same-block probability
to get twice the change in cost. -/
theorem delta_repr (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
    (b : α → Option ℕ) (hb : Measurable b) (op : GraphonOp) (v : α) :
    2*delta μ W hm hw b hb op v = ∫ p, moveTerm W b op (v,p) ∂μ.prod μ := by
  let K (p : α × α) := 1-2*W p
  let c (p : α × α) := sameLabel (b p.1) (b p.2)
  let d (p : α × α) := moveCollision op (b v) (b p.1) (b p.2) (W (v,p.1)) (W (v,p.2))
  have hk : BMeas K := (BMeas.const 1).sub ((BMeas.const 2).mul (BMeas.kernel hm hw))
  have hc : BMeas c := BMeas.same (hb.comp measurable_fst) (hb.comp measurable_snd)
  have hd : BMeas d := by
    apply BMeas.moveCollision' op
    all_goals first | exact measurable_const | fun_prop | (apply (BMeas.kernel hm hw).comp; fun_prop)
  have hnp : ∀ᵐ p ∂μ.prod μ, W p ∈ Icc (0:ℝ) 1 := Eventually.of_forall hw
  unfold delta
  rw [cost_collision W hm hnp,cost_collision W hm hnp]
  simp only [hardPart_collision, movePart_collision]
  change 2*((_ + (∫ p, K p*d p ∂μ.prod μ)/2)-(_+(∫ p, K p*c p ∂μ.prod μ)/2)) =
      ∫ p, K p*(d p-c p) ∂μ.prod μ
  simp_rw [mul_sub]
  rw [integral_sub ((hk.mul hd).int _) ((hk.mul hc).int _)]
  ring

theorem integral_moveTerm (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
    (b : α → Option ℕ) (hb : Measurable b) (op : GraphonOp) :
    (∫ p, moveTerm W b op p ∂μ.prod (μ.prod μ)) = 2*∫ v, delta μ W hm hw b hb op v ∂μ := by
  rw [← integral_const_mul,integral_prod _ ((moveTerm_bm W hm hw b hb op).int _)]
  exact integral_congr_ae (Eventually.of_forall fun v => (delta_repr W hm hw b hb op v).symm)

theorem delta_integrable (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
    (b : α → Option ℕ) (hb : Measurable b) (op : GraphonOp) :
    Integrable (delta μ W hm hw b hb op) μ := by
  have hh := ((moveTerm_bm W hm hw b hb op).int (μ.prod (μ.prod μ))).integral_prod_left
  have he : delta μ W hm hw b hb op = fun v => (1/2:ℝ) * ∫ p, moveTerm W b op (v,p) ∂μ.prod μ :=
    funext fun v => by rw [←delta_repr W hm hw b hb op v]; ring
  rw [he]
  exact hh.const_mul _

theorem pairErr_bm (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
    (b : α → Option ℕ) (hb : Measurable b) : BMeas (fun p : α × α => pairErr W b p.1 p.2) := by
  have hK := BMeas.kernel hm hw
  have hC := BMeas.same (hb.comp measurable_fst) (hb.comp measurable_snd)
  exact hK.add (((BMeas.const 1).sub ((BMeas.const 2).mul hK)).mul hC)

/-- The integral identity for the four genuine relabellings of a hard
partition. The four integrals on the left are the actual differences in
fractional partition cost. -/
theorem graphon_counting_identity (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
    (hs : ∀ x y, W (x,y) = W (y,x)) (b : α → Option ℕ) (hb : Measurable b) :
    (∫ v, delta μ W hm hw b hb .newBlock v ∂μ) + (∫ v, delta μ W hm hw b hb .join v ∂μ) +
    (∫ v, delta μ W hm hw b hb .split v ∂μ) + 2*(∫ v, delta μ W hm hw b hb .single v ∂μ) =
    4*q μ W - ∫ v, (hardDegree μ W b v)^2 ∂μ := by
  let ν := μ.prod (μ.prod μ)
  let F (p : α × α × α) := moveTerm W b .newBlock p + moveTerm W b .join p +
    moveTerm W b .split p + 2*moveTerm W b .single p
  let A (p : α × α × α) := W (p.1,p.2.1)*W (p.1,p.2.2)*(1-W (p.2.1,p.2.2))
  let D (p : α × α × α) := pairErr W b p.1 p.2.1 * pairErr W b p.1 p.2.2
  let C (a : α × α × α → ℝ) (p : α × α × α) := a p + a (triRotate p) + a (triRotate (triRotate p))
  have hr : Measurable (triRotate (α := α)) := by unfold triRotate; fun_prop
  have hC {a : α × α × α → ℝ} (h : BMeas a) : BMeas (C a) := (h.add (h.comp hr)).add ((h.comp hr).comp hr)
  have hF : BMeas F := (((moveTerm_bm W hm hw b hb .newBlock).add (moveTerm_bm W hm hw b hb .join)).add
    (moveTerm_bm W hm hw b hb .split)).add ((BMeas.const 2).mul (moveTerm_bm W hm hw b hb .single))
  have bw := BMeas.kernel hm hw
  have hA : BMeas A := by
    unfold A; apply BMeas.mul
    · apply BMeas.mul <;> (apply bw.comp; fun_prop)
    · apply (BMeas.const 1).sub; apply bw.comp; fun_prop
  have hD : BMeas D := by
    exact ((pairErr_bm W hm hw b hb).comp (u := fun p : α × α × α => (p.1,p.2.1)) (by fun_prop)).mul
      ((pairErr_bm W hm hw b hb).comp (u := fun p : α × α × α => (p.1,p.2.2)) (by fun_prop))
  have hp (p : α × α × α) : C F p = 4*C A p - 2*C D p := by
    rcases p with ⟨x,y,z⟩
    have h := graphon_local_accounting (b x) (b y) (b z) (W (x,y)) (W (x,z)) (W (y,z))
    dsimp only [C,F,A,D,triRotate,moveTerm,pairErr]
    dsimp only [weightedChange] at h
    simp only [hs y x,hs z x,hs z y] at *
    linarith
  have hh : (∫ p, C F p ∂ν) = 4*(∫ p, C A p ∂ν) - 2*(∫ p, C D p ∂ν) := by
    simp only [hp]
    rw [integral_sub (((BMeas.const 4).mul (hC hA)).int _) (((BMeas.const 2).mul (hC hD)).int _),
      integral_const_mul,integral_const_mul]
  have cInt (a : α × α × α → ℝ) (h : BMeas a) : (∫ p, C a p ∂ν) = 3*∫ p,a p ∂ν := cyclicInt μ a h
  rw [cInt F hF,cInt A hA,cInt D hD] at hh
  have intA : (∫ p,A p ∂ν) = 2*q μ W := by
    rw [integral_prod _ (hA.int _)]
    have hh (v : α) : (∫ p, A (v,p) ∂μ.prod μ) = ∫ y, ∫ z, A (v,y,z) ∂μ ∂μ :=
      integral_prod _ ((hA.slice v).int _)
    simp only [hh,q,A]; ring
  have intD : (∫ p,D p ∂ν) = ∫ v,(hardDegree μ W b v)^2 ∂μ := by
    rw [integral_prod _ (hD.int _)]
    apply integral_congr_ae
    refine Eventually.of_forall fun v => ?_
    simpa [D,hardDegree,pow_two] using integral_prod_mul (μ := μ) (ν := μ) (pairErr W b v) (pairErr W b v)
  have hj (op : GraphonOp) := (moveTerm_bm W hm hw b hb op).int ν
  have intF : (∫ p,F p ∂ν) =
      2*(∫ v, delta μ W hm hw b hb .newBlock v ∂μ) + 2*(∫ v, delta μ W hm hw b hb .join v ∂μ) +
      2*(∫ v, delta μ W hm hw b hb .split v ∂μ) + 2*(2*(∫ v, delta μ W hm hw b hb .single v ∂μ)) := by
    dsimp only [F]
    rw [integral_add (f := fun p => moveTerm W b .newBlock p + moveTerm W b .join p +
      moveTerm W b .split p) (g := fun p => 2*moveTerm W b .single p)
      (((hj .newBlock).add (hj .join)).add (hj .split)) ((hj .single).const_mul 2),
      integral_add (f := fun p => moveTerm W b .newBlock p + moveTerm W b .join p)
        ((hj .newBlock).add (hj .join)) (hj .split),integral_add (hj .newBlock) (hj .join),
      integral_const_mul]
    simp only [ν, integral_moveTerm W hm hw b hb]
  rw [intA,intD,intF] at hh
  linarith

end ClusterAnalysis
