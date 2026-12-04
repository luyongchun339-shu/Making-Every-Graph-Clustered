import ClusterAnalysis.NoBlockBase

open MeasureTheory Filter Set
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ p, W p ∈ Icc (0:ℝ) 1)
variable (b : α → Option ℕ) (hb : Measurable b)

include hm hw hb in
private theorem halfFiber_quad_zero (i : ℕ)
    (hh : ∀ᵐ x ∂μ, b x=some i → 2*fiberDegree μ W b i x = fiberMass μ b i) :
    quad μ W (fun x => labelWeight (b x) i) = 0 := by
  let G := fun x => labelWeight (b x) i
  have hg : BMeas G := labelWeight_bmeas b hb i
  have hW := BMeas.kernel hm hw
  have hd : BMeas (fun p : α×α => (1-2*W p)*G p.1*G p.2) :=
    (((BMeas.const 1).sub ((BMeas.const 2).mul hW)).mul (hg.comp measurable_fst)).mul (hg.comp measurable_snd)
  unfold quad
  rw [integral_prod _ (hd.int _)]
  apply integral_eq_zero_of_ae
  filter_upwards [hh] with x hx
  change (∫ y, (1-2*W (x,y))*G x*G y ∂μ) = 0
  by_cases hbx : b x=some i
  · have aux (y : α) : (1 - 2*W (x,y))*G x*G y =
        G y - 2*(W (x,y)*G y) := by
      have hxG : G x = 1 := by simp [G,labelWeight,hbx]
      rw [hxG]; ring
    simp only [aux,integral_sub (hg.int _) ((((hW.slice x).mul hg).int _).const_mul 2),integral_const_mul]
    exact sub_eq_zero.mpr (hx hbx).symm
  · simp [G,labelWeight,hbx]

include hm hw in
/-- Delete all half-degree, nonclique blocks in one countable relabeling.
Every summand of the fractional objective is preserved. -/
theorem remove_half_fibers
    (h : ∀ i, (∀ᵐ p ∂μ.prod μ, b p.1=some i → b p.2=some i → W p=1) ∨
      (∀ᵐ x ∂μ, b x=some i → 2*fiberDegree μ W b i x = fiberMass μ b i)) :
    ∃ (b' : α → Option ℕ) (hb' : Measurable b'),
      cost μ W (hardPart μ b' hb')=cost μ W (hardPart μ b hb) ∧ cliqueFibers μ W b' := by
  classical
  let keep := fun i : ℕ => ∀ᵐ p ∂μ.prod μ, b p.1=some i → b p.2=some i → W p=1
  let clean := fun t : Option ℕ => t.bind (fun i => if keep i then some i else none)
  let b' := clean ∘ b
  have hb' : Measurable b' := (Measurable.of_discrete (f := clean)).comp hb
  have test (x : α) (i : ℕ) : b' x=some i ↔ b x=some i ∧ keep i := by
    cases hy : b x with
    | none => simp [b',clean,hy]
    | some j =>
      by_cases hj : keep j
      · simp [b',clean,hy,hj]; aesop
      · simp [b',clean,hy,hj]; aesop
  have hardF (a : α → Option ℕ) (ha : Measurable a) (i : ℕ) :
      (hardPart μ a ha).f i = (fun x => labelWeight (a x) i) := by
    funext x; simp [hardPart,mixPart]
  refine ⟨b',hb',?_,?_⟩
  · unfold cost
    congr 2
    apply tsum_congr
    intro i
    rw [hardF,hardF]
    by_cases hi : keep i
    · congr 1
      funext x
      simp [labelWeight,test,hi]
    · have hz : (fun x => labelWeight (b' x) i) = 0 := by
        funext x; simp [labelWeight,test,hi]
      rw [hz,halfFiber_quad_zero W hm hw b hb i ((h i).resolve_left hi)]
      simp [quad]
  · intro i
    by_cases hi : keep i
    · filter_upwards [hi] with p hp hx hy using hp ((test _ _).mp hx).1 ((test _ _).mp hy).1
    · exact .of_forall fun p hx => False.elim (hi ((test p.1 i).mp hx).2)

end ClusterAnalysis
