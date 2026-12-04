import ClusterAnalysis.Graphons
import ClusterAnalysis.RigidityForm
import ClusterAnalysis.Existence

open MeasureTheory Filter Set Topology
open scoped ENNReal BigOperators
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

def evalPair (U W : Graphon α μ) (f g : α → ℝ) : ℝ :=
  ∫ p, f p.1 * g p.2 * (repr U p - repr W p) ∂μ.prod μ

private theorem test_bdd (U W : Graphon α μ) {f g : α → ℝ} (hf : BddMeas f) (hg : BddMeas g) :
    BddMeas (fun p : α × α => f p.1*g p.2*(repr U p-repr W p)) :=
  ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).mul
    ((BddMeas.ofUnit (measurable_repr U) (repr_unit U)).sub (BddMeas.ofUnit (measurable_repr W) (repr_unit W)))

theorem unit_test_le (U W : Graphon α μ) {f g : α → ℝ}
    (hm : Measurable f) (hn : Measurable g) (hf : ∀ x, f x ∈ Icc 0 1) (hg : ∀ x, g x ∈ Icc 0 1) :
    |evalPair U W f g| ≤ Graphon.cutNormDiff U W := by
  have h := Graphon.abs_weighted_integral_diff_le U W f g hm hn hf hg
  have hh := (test_bdd U W (BddMeas.ofUnit hm hf) (BddMeas.ofUnit hn hg)).integrable (μ.prod μ)
  unfold evalPair
  rw [integral_prod _ hh]
  have hrU := Measure.ae_ae_of_ae_prod (repr_ae U)
  have hrW := Measure.ae_ae_of_ae_prod (repr_ae W)
  convert h using 2
  apply integral_congr_ae
  filter_upwards [hrU,hrW] with x hx hy
  apply integral_congr_ae
  filter_upwards [hx,hy] with y h₁ h₂
  rw [h₁,h₂]

private theorem eval_quad_sub (U W : Graphon α μ) {a b : α → ℝ} (ha : BddMeas a) (hb : BddMeas b) :
    evalPair U W (a-b) (a-b) = evalPair U W a a - evalPair U W a b -
      evalPair U W b a + evalPair U W b b := by
  have t {f g : α → ℝ} (hf : BddMeas f) (hg : BddMeas g) := (test_bdd U W hf hg).integrable (μ.prod μ)
  unfold evalPair
  erw [← integral_sub (t ha ha) (t ha hb),
      ← integral_sub ((t ha ha).sub (t ha hb)) (t hb ha),
      ← integral_add (((t ha ha).sub (t ha hb)).sub (t hb ha)) (t hb hb)]
  exact integral_congr_ae (.of_forall (fun p => by simp only [Pi.sub_apply]; ring))

private theorem signed_test_le (U W : Graphon α μ) {a : α → ℝ}
    (hm : Measurable a) (hb : ∀ x, |a x| ≤ 1) :
    |evalPair U W a a| ≤ 4*Graphon.cutNormDiff U W := by
  let p (x : α) := max (a x) 0
  let m (x : α) := max (-a x) 0
  have hp : ∀ x, p x ∈ Icc 0 1 := fun x => ⟨le_max_right ..,max_le (le_of_abs_le (hb x)) zero_le_one⟩
  have hq : ∀ x, m x ∈ Icc 0 1 := fun x => ⟨le_max_right ..,max_le (by linarith [(abs_le.mp (hb x)).1]) zero_le_one⟩
  have hpm : Measurable p := hm.max measurable_const
  have hmm : Measurable m := hm.neg.max measurable_const
  have he : a = p-m := by funext x; simp [p,m,max_def]; split_ifs <;> linarith
  rw [he, eval_quad_sub U W (BddMeas.ofUnit hpm hp) (BddMeas.ofUnit hmm hq)]
  have h₁ := abs_le.mp (unit_test_le U W hpm hpm hp hp)
  have h₂ := abs_le.mp (unit_test_le U W hpm hmm hp hq)
  have h₃ := abs_le.mp (unit_test_le U W hmm hpm hq hp)
  have h₄ := abs_le.mp (unit_test_le U W hmm hmm hq hq)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem eval_parallelogram (U W : Graphon α μ) {a b : α → ℝ} (ha : BddMeas a) (hb : BddMeas b) :
    evalPair U W (a+b) (a+b) + evalPair U W (a-b) (a-b) =
      2*(evalPair U W a a + evalPair U W b b) := by
  unfold evalPair
  simp only [Pi.add_apply,Pi.sub_apply]
  erw [← integral_add ((test_bdd U W (ha.add hb) (ha.add hb)).integrable _)
      ((test_bdd U W (ha.sub hb) (ha.sub hb)).integrable _),
      ← integral_add ((test_bdd U W ha ha).integrable _) ((test_bdd U W hb hb).integrable _),
      ← integral_const_mul]
  exact integral_congr_ae (.of_forall (fun p => by dsimp; ring))

/-- Finite Rademacher averaging by successive averaging of the two sign choices. -/
private theorem average_bound (U W : Graphon α μ) (F : ℕ → α → ℝ) (hf : ∀ i, BddMeas (F i))
    (hn : ∀ i x, 0 ≤ F i x) (N : ℕ) (a : α → ℝ) (ha : BddMeas a)
    (hcap : ∀ x, |a x| + ∑ i ∈ Finset.range N, F i x ≤ 1) :
    |evalPair U W a a + ∑ i ∈ Finset.range N, evalPair U W (F i) (F i)| ≤ 4*Graphon.cutNormDiff U W := by
  induction N generalizing a with
  | zero => simpa using signed_test_le U W ha.meas (by simpa using hcap)
  | succ N ih =>
    simp only [Finset.sum_range_succ] at hcap ⊢
    have hb₁ := ih (a+F N) (ha.add (hf N)) (fun x => by
      change |a x+F N x| + _ ≤ 1
      linarith [abs_add_le (a x) (F N x), abs_of_nonneg (hn N x),hcap x])
    have hb₂ := ih (a-F N) (ha.sub (hf N)) (fun x => by
      change |a x-F N x| + _ ≤ 1
      linarith [abs_sub (a x) (F N x), abs_of_nonneg (hn N x),hcap x])
    have he := eval_parallelogram U W ha (hf N)
    have h₁ := abs_le.mp hb₁
    have h₂ := abs_le.mp hb₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem eval_quad_difference (U W : Graphon α μ) {g : α → ℝ} (hg : BddMeas g) :
    quad μ (repr U) g - quad μ (repr W) g = -2 * evalPair U W g g := by
  have hK (A : Graphon α μ) : BddMeas (fun p => (1-2*repr A p)*g p.1*g p.2) :=
    (((BddMeas.const 1).sub ((BddMeas.const 2).mul (BddMeas.ofUnit (measurable_repr A) (repr_unit A)))).mul
      (hg.comp measurable_fst)).mul (hg.comp measurable_snd)
  unfold quad evalPair
  rw [← integral_sub ((hK U).integrable _) ((hK W).integrable _),← integral_const_mul]
  exact integral_congr_ae (.of_forall (fun p => by dsimp; ring))

private def admissible (f : FractionalPartition α μ) : Set α :=
  {x | (∀ i, 0 ≤ f.f i x) ∧ ∀ N, ∑ i ∈ Finset.range N, f.f i x ≤ 1}

private theorem measurable_admissible (f : FractionalPartition α μ) : MeasurableSet (admissible f) := by
  have h₁ (i : ℕ) : MeasurableSet {x | 0 ≤ f.f i x} := measurableSet_le measurable_const (f.meas i)
  have h₂ (N : ℕ) : MeasurableSet {x | ∑ i ∈ Finset.range N, f.f i x ≤ 1} :=
    measurableSet_le (Finset.measurable_fun_sum _ (fun i _ => f.meas i)) measurable_const
  exact ((MeasurableSet.iInter h₁).inter (MeasurableSet.iInter h₂)).congr (by ext; simp [admissible])

private theorem eval_sum_le (U W : Graphon α μ) (f : FractionalPartition α μ) :
    |(∑' i, (quad μ (repr U) (f.f i) - quad μ (repr W) (f.f i)))| ≤ 8*Graphon.cutNormDiff U W := by
  classical
  let F (i : ℕ) := (admissible f).indicator (f.f i)
  have hn i x : 0 ≤ F i x := by
    by_cases hx : x ∈ admissible f
    · simpa [F,hx] using hx.1 i
    · simp [F,hx]
  have hs N x : ∑ i ∈ Finset.range N, F i x ≤ 1 := by
    by_cases hx : x ∈ admissible f
    · simpa [F,hx] using hx.2 N
    · simp [F,hx]
  have hf i : BddMeas (F i) := BddMeas.ofUnit ((f.meas i).indicator (measurable_admissible f))
    (fun x => ⟨hn i x,(Finset.single_le_sum (fun j _ => hn j x) (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (hs (i+1) x)⟩)
  have hgood : ∀ᵐ x ∂μ, x ∈ admissible f :=
    (ae_all_iff.mpr f.nonneg).and (ae_all_iff.mpr f.sum_le)
  have he (A : Graphon α μ) (i : ℕ) : quad μ (repr A) (f.f i) = quad μ (repr A) (F i) := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgood,Measure.quasiMeasurePreserving_snd.ae hgood] with p hx hy
    simp [F,show p.1 ∈ admissible f from hx,show p.2 ∈ admissible f from hy]
  have hN (N : ℕ) : |∑ i ∈ Finset.range N, (quad μ (repr U) (f.f i) - quad μ (repr W) (f.f i))| ≤
      8*Graphon.cutNormDiff U W := by
    have h := average_bound U W F hf hn N (fun _ => 0) (BddMeas.const 0) (by simpa using hs N)
    have hz : evalPair U W (fun _ => 0) (fun _ => 0) = 0 := by simp [evalPair]
    rw [hz,zero_add] at h
    have hd (i : ℕ) : quad μ (repr U) (f.f i) - quad μ (repr W) (f.f i) =
        -2*evalPair U W (F i) (F i) := by rw [he U,he W,eval_quad_difference U W (hf i)]
    simp only [hd, ← Finset.mul_sum,abs_mul]
    norm_num
    linarith
  have hu := f.summable_quad (repr U) (.of_forall (repr_unit U))
  have hw := f.summable_quad (repr W) (.of_forall (repr_unit W))
  exact le_of_tendsto' (hu.sub hw).hasSum.tendsto_sum_nat.abs hN

theorem cost_cutNorm_lipschitz (U W : Graphon α μ) (f : FractionalPartition α μ) :
    |cost μ U.toAEEqFun f - cost μ W.toAEEqFun f| ≤ (9/2)*Graphon.cutNormDiff U W := by
  rw [← cost_congr_kernel (repr_ae U) f,← cost_congr_kernel (repr_ae W) f]
  have h₁ := unit_test_le U W (f := fun _ => 1) (g := fun _ => 1) measurable_const measurable_const
    (fun _ => ⟨zero_le_one,le_rfl⟩) (fun _ => ⟨zero_le_one,le_rfl⟩)
  have hU := (BddMeas.ofUnit (measurable_repr U) (repr_unit U)).integrable (μ.prod μ)
  have hW := (BddMeas.ofUnit (measurable_repr W) (repr_unit W)).integrable (μ.prod μ)
  simp only [evalPair,one_mul,integral_sub hU hW] at h₁
  have hu := f.summable_quad (repr U) (.of_forall (repr_unit U))
  have hw := f.summable_quad (repr W) (.of_forall (repr_unit W))
  have h₂ := eval_sum_le U W f
  rw [hu.tsum_sub hw] at h₂
  unfold cost
  have ha := abs_le.mp h₁
  have hb := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem tau_cutNorm_lipschitz (U W : Graphon α μ) :
    |graphonTau U - graphonTau W| ≤ (9/2)*Graphon.cutNormDiff U W := by
  have oneSide (A B : Graphon α μ) : graphonTau A - (9/2)*Graphon.cutNormDiff A B ≤ graphonTau B := by
    apply le_csInf (Set.range_nonempty_iff_nonempty.mpr ⟨dust μ⟩)
    rintro _ ⟨f,rfl⟩
    have h := (abs_le.mp (cost_cutNorm_lipschitz A B f)).2
    have ht := tau_le_cost _ A.ae_mem_Icc f
    unfold graphonTau
    linarith
  have h := oneSide U W
  have h' := oneSide W U
  rw [Graphon.cutNormDiff_symm W U] at h'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Lemma (continuity), edit distance bound in the genuine graphon cut metric. -/
theorem tau_cutDistance_lipschitz (U W : Graphon α μ) :
    |graphonTau U - graphonTau W| ≤ (9/2)*Graphon.cutDistance U W := by
  have h : |graphonTau U - graphonTau W|/(9/2) ≤ Graphon.cutDistance U W := by
    apply le_csInf (Graphon.cutDistance_set_nonempty U W)
    rintro _ ⟨φ,ψ,hφ,hψ,rfl⟩
    have ht := tau_cutNorm_lipschitz (Graphon.pullback U φ hφ) (Graphon.pullback W ψ hψ)
    rw [graphonTau_pullback,graphonTau_pullback] at ht
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<9/2)).mpr
    linarith
  linarith

end ClusterAnalysis
