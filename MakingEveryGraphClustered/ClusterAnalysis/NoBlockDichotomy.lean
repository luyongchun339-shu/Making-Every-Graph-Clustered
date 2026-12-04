import ClusterAnalysis.NoBlockBase

open MeasureTheory Filter Set
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
variable (b : α → Option ℕ) (hb : Measurable b)

private abbrev singleMove (v : α) := movePart μ b hb v .single W hm (fun x => hw (v,x))

omit [IsProbabilityMeasure μ] in
private theorem single_active {v : α} {i : ℕ} (hv : b v=some i) (y : α) :
    (singleMove W hm hw b hb v (μ := μ)).f (2*i+2) y = W (v,y)*labelWeight (b y) i := by
  cases hy : b y with
  | none => simp [singleMove,movePart,mixPart,noLabel,yesLabel,oldLabel,inside,hv,hy,labelWeight]
  | some j =>
    by_cases h : i=j
    · subst j; simp [singleMove,movePart,mixPart,noLabel,yesLabel,oldLabel,inside,hv,hy,labelWeight]
    · simp [singleMove,movePart,mixPart,noLabel,yesLabel,oldLabel,inside,hv,hy,labelWeight,h,Ne.symm h]

omit [IsProbabilityMeasure μ] in
private theorem single_dust {v x : α} {i : ℕ} (hv : b v=some i) (hx : b x=some i) :
    labelMass (singleMove W hm hw b hb v (μ := μ)) none x = 1-W (v,x) := by
  change 1 - ∑' j, _ = _
  have he (j : ℕ) : (singleMove W hm hw b hb v (μ := μ)).f j x =
      if j=2*i+2 then W (v,x) else 0 := by
    by_cases hj : j=2*i+2
    · subst j; simp [singleMove,movePart,mixPart,noLabel,yesLabel,oldLabel,inside,hv,hx,labelWeight]
    · simp [singleMove,movePart,mixPart,noLabel,yesLabel,oldLabel,inside,hv,hx,labelWeight,hj,Ne.symm hj]
  simp [he]

private theorem single_full_error {v x : α} {i : ℕ} (hv : b v=some i)
    (hx : fiberDegree μ W b i x = fiberMass μ b i) :
    fracError μ W (singleMove W hm hw b hb v) (some (2*i+2)) x =
      degree μ W x - fiberDegree μ W b i v := by
  have hfull := (fiberDegree_full_iff W hm hw b hb i x).mp hx
  have hg := labelWeight_bmeas b hb i
  have hW := BMeas.kernel hm hw
  unfold fracError degree fiberDegree
  rw [← integral_sub ((hW.slice x).int μ) (((hW.slice v).mul hg).int μ)]
  apply integral_congr_ae
  filter_upwards [hfull] with y hy
  rw [single_active W hm hw b hb hv y]
  by_cases hby : b y = some i
  · simp [hy hby,labelWeight,hby]; ring
  · simp [labelWeight,hby]

/-- Applying equality in the error-degree bound to the fourth move rules out
a mixture of saturated and half-degree rows in one hard block. -/
theorem block_dichotomy (hs : ∀ x y, W (x,y)=W (y,x)) {d : ℝ}
    (hard : ∀ᵐ x ∂μ, hardDegree μ W b x = d)
    (moved : ∀ᵐ v ∂μ, ∀ j, ∀ᵐ x ∂μ,
      0 < labelMass (singleMove W hm hw b hb v (μ := μ)) j x →
        fracError μ W (singleMove W hm hw b hb v) j x=d) (i : ℕ) :
    (∀ᵐ p ∂μ.prod μ, b p.1=some i → b p.2=some i → W p=1) ∨
    (∀ᵐ x ∂μ, b x=some i → 2*fiberDegree μ W b i x = fiberMass μ b i) := by
  let B := fun x => b x=some i
  let F := fiberDegree μ W b i
  let m := fiberMass μ b i
  have B1 : MeasurableSet {p : α×α | B p.1} := (hb.comp measurable_fst) (measurableSet_singleton _)
  have B2 : MeasurableSet {p : α×α | B p.2} := (hb.comp measurable_snd) (measurableSet_singleton _)
  have hf : Measurable F := measurable_fiberDegree W hm b hb i
  have hh : ∀ᵐ v ∂μ, ∀ᵐ x ∂μ, B v → B x → W (v,x)<1 → 2*F x=m := by
    filter_upwards [moved] with v hv
    filter_upwards [hv none,hard] with x hx he hvb hxb hlt
    have hp := single_dust W hm hw b hb (μ := μ) hvb hxb
    have hd : degree μ W x = d := hx (by rw [hp]; linarith)
    rw [hardDegree_at_label W hm hw b hb hxb] at he
    dsimp only [F,m]; linarith
  have hh' := (Measure.ae_ae_comm (μ := μ) (ν := μ) (p := fun v x => B v → B x → W (v,x)<1 → 2*F x=m)
    (B1.himp (B2.himp ((measurableSet_lt hm measurable_const).himp
      (measurableSet_eq_fun (measurable_const.mul (hf.comp measurable_snd)) measurable_const))))).mp hh
  have rowChoice : ∀ᵐ x ∂μ, B x → F x=m ∨ 2*F x=m := by
    filter_upwards [hh'] with x hx hxb
    by_cases hhx : 2*F x=m
    · exact Or.inr hhx
    · left
      apply (fiberDegree_full_iff W hm hw b hb i x).mpr
      filter_upwards [hx] with v hv hvb
      rw [hs x v]
      exact le_antisymm (hw _).2 (le_of_not_gt fun hl => hhx (hv hvb hxb hl))
  have hmix : ∀ᵐ v ∂μ, ∀ᵐ x ∂μ, B v → B x → F x=m → 0<W (v,x) → F v=m := by
    filter_upwards [moved] with v hv
    filter_upwards [hv (some (2*i+2)),hard] with x hx he hvb hxb hfull hpos
    have hact : 0 < labelMass (singleMove W hm hw b hb v (μ := μ)) (some (2*i+2)) x := by
      change 0 < (singleMove W hm hw b hb v (μ := μ)).f (2*i+2) x
      simpa [single_active W hm hw b hb hvb x,labelWeight, show b x=some i from hxb] using hpos
    have hmove := hx hact
    rw [single_full_error W hm hw b hb hvb hfull] at hmove
    rw [hardDegree_at_label W hm hw b hb hxb] at he
    dsimp only [F,m] at *
    linarith
  have hmix' := (Measure.ae_ae_comm (μ := μ) (ν := μ) (p := fun v x => B v → B x → F x=m → 0<W (v,x) → F v=m)
    (B1.himp (B2.himp ((measurableSet_eq_fun (hf.comp measurable_snd) measurable_const).himp
      ((measurableSet_lt measurable_const hm).himp
        (measurableSet_eq_fun (hf.comp measurable_fst) measurable_const)))))).mp hmix
  by_cases allFull : ∀ᵐ x ∂μ, B x → F x=m
  · left
    apply (Measure.ae_prod_iff_ae_ae (B1.himp (B2.himp (measurableSet_eq_fun hm measurable_const)))).mpr
    filter_upwards [allFull] with x hx
    by_cases hxb : B x
    · filter_upwards [(fiberDegree_full_iff W hm hw b hb i x).mp (hx hxb)] with y hy _ hyb using hy hyb
    · exact .of_forall fun _ hx' => False.elim (hxb hx')
  · right
    filter_upwards [hmix',rowChoice] with x hx hrow hxb
    apply (hrow hxb).resolve_left
    intro hfull
    apply allFull
    filter_upwards [hx,(fiberDegree_full_iff W hm hw b hb i x).mp hfull] with v hv hvr hvb
    exact hv hvb hxb hfull (by rw [hs v x,hvr hvb]; norm_num)

end ClusterAnalysis
