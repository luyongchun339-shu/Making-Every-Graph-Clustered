import ClusterAnalysis.FiniteGraph
import ClusterAnalysis.OptimalEquality
import Mathlib.Probability.Independence.Basic

open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators unitInterval ENNReal
noncomputable section
namespace ClusterAnalysis
open Clustered

private def encode (v : Fin n) : Option ℕ → ℕ
  | none => 2*v.val+1
  | some i => 2*i

private theorem encoded_error (G : Graph n) (b : Fin n → Option ℕ) (v w : Fin n) :
    (pairError G.edge (fun x => encode x (b x)) v w : ℝ) =
    if v=w then 0 else errorAt (b v) (b w) (adjacency G (v,w)) := by
  classical
  by_cases eq : v=w
  · simp [eq,pairError]
  have ne : v.val ≠ w.val := fun e => eq (Fin.ext e)
  have lab (a d : Option ℕ) : sameLabel a d =
      if encode v a = encode w d then (1:ℝ) else 0 := by
    cases a with
    | none =>
      cases d <;> simp only [sameLabel,encode] <;> split_ifs <;> first | rfl | omega
    | some i =>
      cases d with
      | none => simp only [sameLabel,labelWeight,encode,reduceCtorEq,if_false]; split_ifs <;> first | rfl | omega
      | some j =>
        by_cases e : i=j
        · subst j; simp [sameLabel,labelWeight,encode]
        · have hn : 2*i ≠ 2*j := by omega
          simp [sameLabel,labelWeight,encode,hn,Ne.symm e]
  simp only [pairError,if_neg eq,errorAt,lab]
  cases he : G.edge v w <;> by_cases heq : encode v (b v) = encode w (b w) <;>
    norm_num [adjacency,he,heq]

private theorem err_nonneg (a b : Option ℕ) {z : ℝ} (hz : z ∈ Icc 0 1) :
    0 ≤ errorAt a b z := by
  cases a with
  | none => simpa [errorAt,sameLabel] using hz.1
  | some i =>
    by_cases h : b = some i <;> simp [errorAt,sameLabel,labelWeight,h] <;> linarith [hz.1,hz.2]

private abbrev ensemble (n : ℕ) : Measure (Fin n → I) := Measure.pi (fun _ : Fin n => (volume : Measure I))

private theorem pair_samples {v w : Fin n} (hne : v ≠ w) :
    MeasurePreserving (fun t : Fin n → I => (t v,t w)) (ensemble n) ((volume : Measure I).prod volume) := by
  have hind := iIndepFun_pi (μ := fun _ : Fin n => (volume : Measure I))
    (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have h := (hind.indepFun hne).map_prod_eq_prod_map_map
    ((measurable_pi_apply v).aemeasurable) ((measurable_pi_apply w).aemeasurable)
  refine ⟨(measurable_pi_apply v).prodMk (measurable_pi_apply w),?_⟩
  simpa only [id_eq,(measurePreserving_eval _ v).map_eq,(measurePreserving_eval _ w).map_eq] using h

private theorem sample_bound (G : Graph n) (L : Fin n × I → Option ℕ) (hm : Measurable L) :
    2*(G.tau : ℝ) ≤ ∑ v, ∑ w, ∫ p : I × I,
      errorAt (L (v,p.1)) (L (w,p.2)) (adjacency G (v,w)) ∂(volume.prod volume) := by
  let D (v w : Fin n) (p : I × I) := errorAt (L (v,p.1)) (L (w,p.2)) (adjacency G (v,w))
  let H (v w : Fin n) (t : Fin n → I) := if v=w then 0 else D v w (t v,t w)
  have dBm (v w : Fin n) : BMeas (D v w) := by
    unfold D errorAt
    have h₁ : Measurable (fun p : I × I => L (v,p.1)) := hm.comp (measurable_const.prodMk measurable_fst)
    have h₂ : Measurable (fun p : I × I => L (w,p.2)) := hm.comp (measurable_const.prodMk measurable_snd)
    bmSolve
  have hi (v w : Fin n) : Integrable (H v w) (ensemble n) := by
    by_cases e : v=w
    · simp [H,e]
    · simpa only [H,if_neg e] using ((dBm v w).comp ((measurable_pi_apply v).prodMk (measurable_pi_apply w))).int (ensemble n)
  have hpoint (t : Fin n → I) : 2*(G.tau : ℝ) ≤ ∑ v, ∑ w, H v w t := by
    let b := fun v => L (v,t v)
    have h : (G.tau : ℝ) ≤ G.cost (fun x => encode x (b x)) := by exact_mod_cast G.tau_le _
    have hh := ordered_cost_real G (fun x => encode x (b x))
    simp_rw [encoded_error G b] at hh
    apply le_trans _ hh.le
    linarith
  have hint := integral_mono_ae (μ := ensemble n) (integrable_const (2*(G.tau : ℝ)))
    (integrable_finsetSum Finset.univ (fun v _ => integrable_finsetSum Finset.univ (fun w _ => hi v w)))
    (Eventually.of_forall hpoint)
  simp only [integral_const,probReal_univ,one_smul] at hint
  rw [integral_finsetSum _ (fun v _ => integrable_finsetSum _ (fun w _ => hi v w))] at hint
  simp_rw [integral_finsetSum _ (fun w _ => hi _ w)] at hint
  apply hint.trans
  apply Finset.sum_le_sum; intro v _
  apply Finset.sum_le_sum; intro w _
  by_cases e : v=w
  · simp only [H,if_pos e,integral_zero]
    exact integral_nonneg_of_ae (.of_forall (fun p => err_nonneg _ _ (adjacency_unit G _)))
  · have hp := pair_samples e
    have he := integral_map (μ := ensemble n) hp.measurable.aemeasurable (dBm v w).meas.aestronglyMeasurable
    rw [hp.map_eq] at he
    simpa [H,e,D] using he.symm.le

private theorem product_label_cost [NeZero n] (G : Graph n) (L : Fin n × I → Option ℕ) (hm : Measurable L) :
    2*cost ((vertexMeasure n).prod (volume : Measure I)) (adjacency G ∘ Prod.map Prod.fst Prod.fst)
      (hardPart _ L hm) = ((n:ℝ)⁻¹)^2 * ∑ v, ∑ w, ∫ p : I × I,
      errorAt (L (v,p.1)) (L (w,p.2)) (adjacency G (v,w)) ∂volume.prod volume := by
  let M := (vertexMeasure n).prod (volume : Measure I)
  let K : (Fin n × I) × (Fin n × I) → ℝ := adjacency G ∘ Prod.map (Prod.fst : Fin n × I → Fin n) Prod.fst
  have hK : Measurable K := (Measurable.of_discrete (f := adjacency G)).comp (measurable_fst.prodMap measurable_fst)
  have hB : ∀ p, K p ∈ Icc (0:ℝ) 1 := fun _ => adjacency_unit G _
  have hD := pairErr_bm K hK hB L hm
  have hE := hD.marginal (μ := M)
  rw [← integral_hardDegree K hK hB L hm]
  rw [integral_prod (hardDegree M K L) (hE.int M),vertex_average]
  have hey (v : Fin n) (t : I) : hardDegree M K L (v,t) =
      (n:ℝ)⁻¹* ∑ w, ∫ s : I, errorAt (L (v,t)) (L (w,s)) (adjacency G (v,w)) := by
    unfold hardDegree
    rw [integral_prod _ ((hD.slice (v,t)).int M),vertex_average]
    rfl
  change (n:ℝ)⁻¹ * (∑ v, ∫ t : I, hardDegree M K L (v,t)) = _
  simp_rw [hey,integral_const_mul]
  rw [← Finset.mul_sum,pow_two,← mul_assoc]
  congr 2
  funext v
  have hpair (w : Fin n) : BMeas (fun p : I × I => errorAt (L (v,p.1)) (L (w,p.2)) (adjacency G (v,w))) :=
    hD.comp (u := fun p : I × I => ((v,p.1),(w,p.2))) (by fun_prop)
  rw [integral_finsetSum _ (fun w _ => ((hpair w).marginal (μ := (volume : Measure I))).int _)]
  exact Finset.sum_congr rfl (fun w _ => (integral_prod _ ((hpair w).int _)).symm)

theorem graphStep_tau_lower [NeZero n] (G : Graph n) :
    (G.tau : ℝ)/(n:ℝ)^2 ≤ graphonTau (graphStep G) := by
  rw [graphStep_tau]
  let μ := vertexMeasure n
  obtain ⟨f,ho⟩ := exists_optimal μ (adjacency G) (Measurable.of_discrete ..) (.of_forall (adjacency_unit G))
  let L := liftedLabel f
  have hm := measurable_liftedLabel f
  have h := product_label_cost G L hm
  rw [show hardPart (μ.prod volume) L hm = purified f from purified_hardPart f,cost_purified,
      ho] at h
  · have hb := sample_bound G L hm
    have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hscale := mul_le_mul_of_nonneg_left hb (sq_nonneg (n:ℝ)⁻¹)
    change _ = _ at h
    rw [← h] at hscale
    change (G.tau : ℝ)/(n:ℝ)^2 ≤ tau μ (adjacency G)
    rw [div_eq_mul_inv,← inv_pow]
    linarith
  · exact Measurable.of_discrete ..

theorem graphStep_tau_upper [NeZero n] (G : Graph n) :
    graphonTau (graphStep G) ≤ (G.tau:ℝ)/(n:ℝ)^2 + 1/(2*n) := by
  rw [graphStep_tau]
  let μ := vertexMeasure n
  let b (v : Fin n) := some (G.optimum v)
  have hbm : Measurable b := Measurable.of_discrete
  have h := integral_hardDegree (adjacency G) (Measurable.of_discrete ..) (adjacency_unit G) b hbm (μ := μ)
  change (∫ v, ∫ w, errorAt (b v) (b w) (adjacency G (v,w)) ∂vertexMeasure n ∂vertexMeasure n) = _ at h
  simp_rw [vertex_average, ← Finset.mul_sum] at h
  have hpair (v w : Fin n) : errorAt (b v) (b w) (adjacency G (v,w)) =
      (pairError G.edge G.optimum v w : ℝ) + (if w=v then 1 else 0) := by
    by_cases e : w=v
    · subst w; simp [b,errorAt,adjacency,G.loopless,pairError,sameLabel,labelWeight]
    · have en := Ne.symm e
      by_cases hb : G.optimum v = G.optimum w
      · cases h : G.edge v w <;> norm_num [h,b,errorAt,adjacency,pairError,sameLabel,labelWeight,e,en,hb]
      · cases h : G.edge v w <;> norm_num [h,b,errorAt,adjacency,pairError,sameLabel,labelWeight,e,en,hb,Ne.symm hb]
  simp_rw [hpair,Finset.sum_add_distrib] at h
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one, ← ordered_cost_real] at h
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have ht := tau_le_cost (μ := μ) (adjacency G) (.of_forall (adjacency_unit G)) (hardPart μ b hbm)
  change _ ≤ _ at ht
  change _ = 2*cost μ (adjacency G) (hardPart μ b hbm) at h
  apply ht.trans
  change _ ≤ ((G.cost G.optimum):ℝ)/(n:ℝ)^2 + 1/(2*n)
  field_simp [hn] at h ⊢
  nlinarith

end ClusterAnalysis
