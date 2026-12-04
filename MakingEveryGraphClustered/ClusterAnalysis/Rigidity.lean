import ClusterAnalysis.RigidityClasses

/-! The rigidity classification in the paper, following its no-blocks lemma.
On a genuine countably generated probability space, an extremal regular
kernel with optimal dust has a finite measurable equal-weight partition. -/
open MeasureTheory Filter Set
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α) [IsProbabilityMeasure μ] (W : α × α → ℝ)

theorem graphon_rigidity [MeasurableSpace.CountablyGenerated α]
    (hm : Measurable W) (bound : ∀ p, W p ∈ Icc 0 1)
    (sym : ∀ x y, W (x,y) = W (y,x)) {t : ℝ} (ht : 0<t)
    (dust_opt : tau μ W = (∫ p, W p ∂μ.prod μ)/2)
    (regular : ∀ᵐ x ∂μ, degree μ W x = 2*t) (sharp : q μ W = t^2) :
    ∃ (k : ℕ) (_ : 0<k) (c : α → Fin k), Measurable c ∧
      (∀ i, μ.real (c ⁻¹' {i}) = 1/(k:ℝ)) ∧
      (∀ᵐ p ∂μ.prod μ, W p = if c p.1 = c p.2 then 1/2 else 0) ∧
      t = 1/(4*(k:ℝ)) := by
  classical
  have hW := BddMeas.ofUnit hm bound
  have hrow := rigidity_rows μ W hm bound sym ht dust_opt regular sharp
  have hgood : ∀ᵐ x ∂μ, μ.real (rowClass μ W x) = 4*t ∧
      (fun y => W (x,y)) =ᵐ[μ] (rowClass μ W x).indicator (fun _ => (1/2:ℝ)) := by
    filter_upwards [hrow] with x hx
    have he := support_eq_class μ W hW sym x (by rw [hx.1]; positivity) hx.2.1 hx.2.2
    refine ⟨(measureReal_congr he).symm.trans hx.1, ?_⟩
    filter_upwards [he,hx.2.1] with y hy hfy
    have hb : y ∈ rowSupport W x ↔ y ∈ rowClass μ W x := Iff.of_eq hy
    by_cases h : y ∈ rowSupport W x
    · simpa [h,hb.mp h] using hfy
    · simpa [h,(not_congr hb).mp h] using hfy
  let T : Set (Set α) := {A | ∃ x, A = rowClass μ W x ∧ μ.real A = 4*t}
  let Tset := fun A : T => A.val
  have hmeas (A : T) : MeasurableSet (Tset A) := by
    obtain ⟨x,hx,_⟩ := A.property
    change MeasurableSet A.val
    rw [hx]
    exact measurable_rowClass μ W hW x
  have hmass (A : T) : μ.real (Tset A) = 4*t := by
    obtain ⟨_,_,h⟩ := A.property
    exact h
  have hdisj : Pairwise (fun A B : T => Disjoint (Tset A) (Tset B)) := by
    intro A B hne
    refine Set.disjoint_left.mpr (fun x hx hy => ?_)
    obtain ⟨a,ha,_⟩ := A.property
    obtain ⟨b,hb,_⟩ := B.property
    change x ∈ A.val at hx
    change x ∈ B.val at hy
    rw [ha] at hx; rw [hb] at hy
    exact hne (Subtype.ext (ha.trans ((rowClass_eq_of_common μ W hx hy).trans hb.symm)))
  have hf := Measure.finite_const_le_meas_of_disjoint_iUnion μ
    (ENNReal.ofReal_pos.mpr (by positivity : 0<4*t)) hmeas hdisj (measure_ne_top _ _)
  have hall (A : T) : ENNReal.ofReal (4*t) ≤ μ (Tset A) := by
    rw [← hmass A,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  haveI : Finite T := Set.finite_univ_iff.mp (by simpa only [hall,Set.setOf_true] using hf)
  letI : Fintype T := Fintype.ofFinite T
  obtain ⟨x₀,hx₀⟩ := hgood.exists
  let A₀ : T := ⟨rowClass μ W x₀, x₀, rfl, hx₀.1⟩
  let k := Fintype.card T
  have hk : 0 < k := @Fintype.card_pos T _ ⟨A₀⟩
  let e : T ≃ Fin k := Fintype.equivFin T
  let B (i : Fin k) := Tset (e.symm i)
  have hmB (i : Fin k) : MeasurableSet (B i) := hmeas _
  have hB (i : Fin k) : μ.real (B i) = 4*t := hmass _
  have hDis : Pairwise (fun i j => Disjoint (B i) (B j)) :=
    fun _ _ hij => hdisj (fun h => hij (e.symm.injective h))
  have hd : ∀ᵐ x ∂μ, ∃ i, x ∈ B i := by
    filter_upwards [hgood] with x hx
    let A : T := ⟨rowClass μ W x, x,rfl,hx.1⟩
    refine ⟨e A, ?_⟩
    simp only [B,Equiv.symm_apply_apply]
    change (fun z => W (x,z)) =ᵐ[μ] (fun z => W (x,z))
    rfl
  let U := ⋃ i, B i
  have hmU : MeasurableSet U := MeasurableSet.iUnion hmB
  have hcU : U =ᵐ[μ] Set.univ := by
    filter_upwards [hd] with x hx
    apply propext
    change x ∈ U ↔ x ∈ Set.univ
    simpa [U] using hx
  have count : (k:ℝ)*(4*t)=1 := by
    have he := measureReal_iUnion_fintype hDis hmB (μ := μ)
    change μ.real U = _ at he
    rw [measureReal_congr hcU, probReal_univ] at he
    simpa [hB] using he.symm
  let i₀ := e A₀
  let c (x : α) : Fin k := if h : ∃ i, x ∈ B i then h.choose else i₀
  have hci {i : Fin k} {x : α} (hx : x ∈ B i) : c x = i := by
    have hp : ∃ j, x ∈ B j := ⟨i,hx⟩
    simp only [c,dif_pos hp]
    by_contra h
    exact Set.disjoint_left.mp (hDis h) hp.choose_spec hx
  have hcm : Measurable c := by
    apply measurable_to_countable'
    intro i
    by_cases hi : i=i₀
    · have he : c ⁻¹' {i} = B i ∪ Uᶜ := by
        ext x
        by_cases h : ∃ j, x ∈ B j
        · obtain ⟨j,hj⟩ := h
          have hu : x ∈ U := mem_iUnion.mpr ⟨j,hj⟩
          simp only [mem_preimage,mem_singleton_iff,mem_union,mem_compl_iff,hu,not_true_eq_false,or_false,hci hj]
          exact ⟨fun h => h ▸ hj, fun h => (hci hj).symm.trans (hci h)⟩
        · have hu : x ∉ U := fun hu => h (mem_iUnion.mp hu)
          simp [c,h,hi,hu]
      rw [he]
      exact (hmB i).union hmU.compl
    · have he : c ⁻¹' {i} = B i := by
        ext x
        by_cases h : ∃ j, x ∈ B j
        · obtain ⟨j,hj⟩ := h
          simp only [mem_preimage,mem_singleton_iff,hci hj]
          exact ⟨fun h => h ▸ hj, fun h => (hci hj).symm.trans (hci h)⟩
        · have hn : x ∉ B i := fun hh => h ⟨i, hh⟩
          simp [c,h,Ne.symm hi,hn]
      rw [he]
      exact hmB _
  have hcf (i : Fin k) : c ⁻¹' {i} =ᵐ[μ] B i := by
    filter_upwards [hd] with x ⟨j,hj⟩
    apply propext
    change c x = i ↔ x ∈ B i
    rw [hci hj]
    exact ⟨fun h => h ▸ hj, fun h => (hci hj).symm.trans (hci h)⟩
  have hkn : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  refine ⟨k,hk,c,hcm,fun i => ?_,?_,?_⟩
  · rw [measureReal_congr (hcf i),hB]
    apply (eq_div_iff hkn).mpr
    linarith only [count]
  · have hms : MeasurableSet {p : α×α |
        W p = if c p.1 = c p.2 then 1/2 else 0} :=
      measurableSet_eq_fun hm (Measurable.ite (measurableSet_eq_fun (hcm.comp measurable_fst)
        (hcm.comp measurable_snd)) measurable_const measurable_const)
    apply (Measure.ae_prod_iff_ae_ae hms).mpr
    filter_upwards [hgood] with x hx
    let A : T := ⟨rowClass μ W x, x,rfl,hx.1⟩
    have he : B (e A) = rowClass μ W x := by simp [B,Tset,A]
    have hcx : c x = e A := by
      apply hci
      rw [he]
      change (fun z => W (x,z)) =ᵐ[μ] (fun z => W (x,z))
      rfl
    filter_upwards [hx.2,hcf (e A)] with y hy hcy
    have hg : (c y = e A) ↔ y ∈ rowClass μ W x := by
      change (y ∈ c ⁻¹' {e A}) ↔ y ∈ rowClass μ W x
      rw [← he]
      exact Iff.of_eq hcy
    by_cases hyy : c y = e A
    · simp only [hcx,hyy]
      simpa [hg.mp hyy] using hy
    · simp only [hcx,if_neg (Ne.symm hyy)]
      simpa [not_congr hg |>.mp hyy] using hy
  · apply (eq_div_iff (mul_ne_zero (by norm_num) hkn)).mpr
    linarith only [count]

end ClusterAnalysis
