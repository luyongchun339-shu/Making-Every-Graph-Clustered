import ClusterAnalysis.WeightedRound
open scoped BigOperators
noncomputable section
namespace ClusterAnalysis.Transfer
variable {A I : Type*} [Fintype A] [DecidableEq I]

private def bad (p q : A → I) (x : A) : ℝ := if p x=q x then 0 else 1

private theorem bad_sum (w : A → ℝ) (p q : A → I) :
    (∑ x, w x * bad p q x) = badWeight w p q := by
  unfold badWeight
  apply Finset.sum_congr rfl
  intro x _
  by_cases he : p x=q x <;> simp [bad,he]

theorem relabel_mass (w : A → ℝ) (hw : ∀ x, 0 ≤ w x) (p q : A → I) (i : I) :
    |(∑ x, if q x=i then w x else 0)-(∑ x, if p x=i then w x else 0)| ≤ badWeight w p q := by
  rw [←Finset.sum_sub_distrib,←bad_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro x _
  by_cases h₀ : p x=q x <;> by_cases h₁ : p x=i <;> by_cases h₂ : q x=i <;> simp_all [bad,abs_of_nonneg]

private theorem abs_rect_le (w : A → ℝ) (hw : ∀ x, 0 ≤ w x) (D : A → A → ℝ) (s t : Finset A) :
    |rect w D s t| ≤ ∑ x, w x * ∑ y, w y * |D x y| := by
  unfold rect
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (Finset.sum_le_univ_sum_of_nonneg (s:=s) (fun x =>
    mul_nonneg (hw x) (Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (abs_nonneg _))))
  apply Finset.sum_le_sum
  intro x _
  rw [abs_mul,abs_of_nonneg (hw x)]
  apply mul_le_mul_of_nonneg_left _ (hw x)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [abs_mul,abs_of_nonneg (hw _)] using
    Finset.sum_le_univ_sum_of_nonneg (s:=t) (fun y => mul_nonneg (hw y) (abs_nonneg (D x y)))

theorem relabel_rect (w : A → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x = 1)
    (p q : A → I) (s t : Finset A) :
    |rect w (fun x y => half (p x) (p y) - half (q x) (q y)) s t| ≤ badWeight w p q := by
  apply (abs_rect_le w hw _ s t).trans
  have hp (x y : A) : |half (p x) (p y) - half (q x) (q y)| ≤ (bad p q x + bad p q y)/2 := by
    by_cases hx : p x=q x <;> by_cases hy : p y=q y <;> by_cases h₁ : p x=p y <;>
      by_cases h₂ : q x=q y <;> simp_all [half,bad] <;> norm_num
  calc
    _ ≤ ∑ x, w x * ∑ y, w y*((bad p q x + bad p q y)/2) := by
      apply Finset.sum_le_sum; intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      apply Finset.sum_le_sum; intro y _
      exact mul_le_mul_of_nonneg_left (hp x y) (hw y)
    _ = badWeight w p q := by
      have he (x : A) : ∑ y, w y*((bad p q x + bad p q y)/2) = (bad p q x + badWeight w p q)/2 := by
        simp only [←mul_div_assoc,mul_add,←Finset.sum_div,Finset.sum_add_distrib,←Finset.sum_mul,hm,one_mul,bad_sum]
      simp_rw [he]
      simp only [←mul_div_assoc,mul_add,←Finset.sum_div,Finset.sum_add_distrib,←Finset.sum_mul,hm,one_mul,bad_sum]
      ring

theorem relabel_close (w : A → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x = 1)
    (p q : A → I) (G : A → A → ℝ) (e : ℝ)
    (hc : ∀ s t, |rect w (fun x y => G x y-half (p x) (p y)) s t| ≤ e) (s t : Finset A) :
    |rect w (fun x y => G x y-half (q x) (q y)) s t| ≤ e+badWeight w p q := by
  have he : rect w (fun x y => G x y-half (q x) (q y)) s t =
      rect w (fun x y => G x y-half (p x) (p y)) s t +
      rect w (fun x y => half (p x) (p y)-half (q x) (q y)) s t := by
    simp only [rect,←Finset.sum_add_distrib,←mul_add]
    apply Finset.sum_congr rfl; intro x _
    congr 1
    apply Finset.sum_congr rfl; intro y _
    ring
  rw [he]
  exact (abs_add_le ..).trans (add_le_add (hc s t) (relabel_rect w hw hm p q s t))

end ClusterAnalysis.Transfer
