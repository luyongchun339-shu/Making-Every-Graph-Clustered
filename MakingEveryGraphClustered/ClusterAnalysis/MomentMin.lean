import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
namespace ClusterAnalysis

/-- Nonnegative finite proportions with prescribed first and second moments. -/
def MomentFeasible {m : ℕ} (s : ℝ) (x : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∑ i, (x i)^2 = s

def CubicMinimizer {m : ℕ} (s : ℝ) (x : Fin m → ℝ) : Prop :=
  MomentFeasible s x ∧ ∀ y : Fin m → ℝ, MomentFeasible s y → ∑ i, (x i)^3 ≤ ∑ i, (y i)^3

/-- On each nonempty finite moment fiber the cubic minimum is attained. -/
theorem exists_cubic_minimizer {m : ℕ} {s : ℝ} (h : ∃ x : Fin m → ℝ, MomentFeasible s x) :
    ∃ x : Fin m → ℝ, CubicMinimizer s x := by
  let S := {x : Fin m → ℝ | MomentFeasible s x}
  have csum (d : ℕ) : Continuous (fun x : Fin m → ℝ => ∑ i, (x i)^d) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).pow d)
  have hc : IsClosed S := by
    have h₁ : IsClosed {x : Fin m → ℝ | ∀ i, 0 ≤ x i} := by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h₂ : IsClosed {x : Fin m → ℝ | ∑ i,x i = 1} := by
      apply isClosed_eq _ continuous_const
      simpa using csum 1
    exact h₁.inter (h₂.inter (isClosed_eq (csum 2) continuous_const))
  have hbox : S ⊆ Set.Icc (fun _ => (0:ℝ)) (fun _ => (1:ℝ)) := by
    intro x hx
    refine ⟨hx.1,fun i => ?_⟩
    exact (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans_eq hx.2.1
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hc hbox
  obtain ⟨x,hx,hmin⟩ := hcompact.exists_isMinOn h (csum 3).continuousOn
  exact ⟨x,hx,fun y hy => hmin hy⟩

/-- If one entry of a positive triple is strictly larger than each of the
other two, the triple admits an improving perturbation on the same moment
fiber. It works both when the smaller entries are different and when they coincide. -/
theorem triple_improvement {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hab : b < a) (hac : c < a) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      A+B+C = a+b+c ∧ A^2+B^2+C^2 = a^2+b^2+c^2 ∧ A^3+B^3+C^3 < a^3+b^3+c^3 := by
  let d := min (a-b) (a-c)
  let e := min (d/4) (b*c/(4*(a+1)))
  have hd : 0 < d := lt_min (sub_pos.mpr hab) (sub_pos.mpr hac)
  have ha : 0 < a := hb.trans hab
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have he₁ : e ≤ (a-b)/4 := le_trans (min_le_left ..) (by dsimp [d]; gcongr; exact min_le_left ..)
  have he₂ : e ≤ (a-c)/4 := le_trans (min_le_left ..) (by dsimp [d]; gcongr; exact min_le_right ..)
  have he₃ : e*(4*(a+1)) ≤ b*c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let R := ((b-c)/2)^2 + (2*a-b-c-3*e)*e
  have hR : 0 ≤ R := add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) he.le)
  let t := Real.sqrt R
  have ht : t^2 = R := Real.sq_sqrt hR
  let u := (b+c)/2+e
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have ht' : t ≤ u := by
    have h : 0 ≤ u^2 - t^2 := by
      rw [ht]
      dsimp [R,u]
      nlinarith [mul_pos he hb,mul_pos he hc,mul_pos he ha,sq_nonneg e]
    nlinarith [Real.sqrt_nonneg R, sq_nonneg (t-u)]
  refine ⟨a-2*e,u+t,u-t,by linarith,add_nonneg hu (Real.sqrt_nonneg R),sub_nonneg.mpr ht',?_,?_,?_⟩
  · dsimp [u]; ring
  · dsimp [u,R] at *
    linear_combination 2*ht
  · have hdiff : (a-2*e)^3+(u+t)^3+(u-t)^3 - (a^3+b^3+c^3) = -6*e*(a-b-2*e)*(a-c-2*e) := by
      dsimp [u,R] at *
      linear_combination (6*((b+c)/2+e))*ht
    have h₁ : 0 < a-b-2*e := by linarith
    have h₂ : 0 < a-c-2*e := by linarith
    linarith [mul_pos (mul_pos (show 0<6*e by positivity) h₁) h₂]

private def replaceThree {m : ℕ} (x : Fin m → ℝ) (i j k : Fin m) (A B C : ℝ) (l : Fin m) : ℝ :=
  if l=i then A else if l=j then B else if l=k then C else x l

private theorem replaced_sum {m : ℕ} (x : Fin m → ℝ) (i j k : Fin m) (A B C : ℝ)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (g : ℝ → ℝ) :
    ∑ l, g (replaceThree x i j k A B C l) =
    ∑ l, g (x l) + (g A-g (x i)) + (g B-g (x j)) + (g C-g (x k)) := by
  have h (l : Fin m) : g (replaceThree x i j k A B C l) = g (x l) +
      (if l=i then g A-g (x i) else 0) + (if l=j then g B-g (x j) else 0) +
      (if l=k then g C-g (x k) else 0) := by
    by_cases h : l=i
    · subst l; simp [replaceThree,hij,hik]
    by_cases h' : l=j
    · subst l; simp [replaceThree,h,hjk]
    by_cases h'' : l=k
    · subst l; simp [replaceThree,h,h']
    · simp [replaceThree,h,h',h'']
  simp [h,Finset.sum_add_distrib]

private theorem cannot_have_two_smaller {m : ℕ} {s : ℝ} {x : Fin m → ℝ} (hm : CubicMinimizer s x)
    {i j k : Fin m} (hjk : j≠k) (hj : 0 < x j) (hk : 0 < x k) (hij : x j < x i) (hik : x k < x i) :
    False := by
  obtain ⟨A,B,C,hA,hB,hC,h1,h2,h3⟩ := triple_improvement hj hk hij hik
  have heij : i≠j := fun e => (ne_of_gt hij) (congrArg x e)
  have heik : i≠k := fun e => (ne_of_gt hik) (congrArg x e)
  let y := replaceThree x i j k A B C
  have re := replaced_sum x i j k A B C heij heik hjk
  have hsum : (∑ l, y l) = ∑ l, x l := by
    have h := re id; simp only [id_eq] at h
    dsimp [y]; linarith
  have hs (n : ℕ) : (∑ l, (y l)^n) = ∑ l, (x l)^n + (A^n-(x i)^n) + (B^n-(x j)^n) + (C^n-(x k)^n) :=
    re (· ^ n)
  have hy : MomentFeasible s y := by
    refine ⟨?_,hsum.trans hm.1.2.1,?_⟩
    · intro l
      dsimp [y,replaceThree]
      split <;> first | assumption | (split <;> first | assumption | (split <;> first | assumption | exact hm.1.1 _))
    · rw [hs,hm.1.2.2]; linarith
  have hz := hm.2 y hy
  rw [hs] at hz
  linarith

/-- The shape of every global minimizer. Either every positive entry is the
same, or there are two positive values and the smaller occurs exactly once. -/
theorem cubic_minimizer_shape {m : ℕ} {s : ℝ} {x : Fin m → ℝ} (hm : CubicMinimizer s x) :
    (∃ a : ℝ, 0<a ∧ ∀ i, 0<x i → x i=a) ∨
    ∃ (a b : ℝ) (j : Fin m), 0<b ∧ b<a ∧ x j=b ∧ (∃ i, x i=a) ∧
      ∀ i, 0<x i → i≠j → x i=a := by
  classical
  obtain ⟨z,hz⟩ : ∃ i, 0 < x i := by
    by_contra! h
    have h' (i) : x i=0 := le_antisymm (h i) (hm.1.1 i)
    have hh := hm.1.2.1
    simp [h'] at hh
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ x ⟨z,Finset.mem_univ _⟩
  have hmax (l) : x l ≤ x i := hi l (Finset.mem_univ l)
  by_cases h : ∀ j, 0<x j → x j=x i
  · exact Or.inl ⟨x i, hz.trans_le (hmax z),h⟩
  · push Not at h
    obtain ⟨j,hj,hne⟩ := h
    refine Or.inr ⟨x i,x j,j,hj,lt_of_le_of_ne (hmax j) hne,rfl,⟨i,rfl⟩,?_⟩
    intro k hk hkj
    by_contra hki
    exact cannot_have_two_smaller hm (Ne.symm hkj) hj hk (lt_of_le_of_ne (hmax j) hne) (lt_of_le_of_ne (hmax k) hki)

end ClusterAnalysis
