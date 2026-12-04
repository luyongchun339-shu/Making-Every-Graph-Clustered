import Mathlib.Tactic
open scoped BigOperators
noncomputable section

namespace ClusterAnalysis.Transfer

variable {A V I : Type*} [Fintype A] [Fintype I] [DecidableEq I]

def half (a b : I) : ℝ := if a = b then 1/2 else 0

def rect (w : A → ℝ) (D : A → A → ℝ) (S T : Finset A) : ℝ :=
  ∑ x ∈ S, w x * ∑ y ∈ T, w y * D x y

private theorem total_abs (g : A → ℝ) (e : ℝ) (h : ∀ S : Finset A, |∑ x ∈ S, g x| ≤ e) :
    ∑ x, |g x| ≤ 2*e := by
  classical
  let s := Finset.univ.filter fun x => 0 ≤ g x
  let t := Finset.univ.filter fun x => ¬ 0 ≤ g x
  have h1 : ∑ x ∈ s, |g x| = ∑ x ∈ s, g x := Finset.sum_congr rfl (fun x hx =>
    abs_of_nonneg (Finset.mem_filter.mp hx).2)
  have h2 : ∑ x ∈ t, |g x| = -(∑ x ∈ t, g x) := by
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x hx => abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hx).2))
  rw [←Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => 0≤g x)]
  change (∑ x ∈ s, |g x|)+(∑ x ∈ t, |g x|) ≤ _
  rw [h1,h2]
  linarith [(abs_le.mp (h s)).2,(abs_le.mp (h t)).1]

def badWeight (w : A → ℝ) (p q : A → I) := ∑ x, if p x = q x then 0 else w x

private theorem point_error (m : ℝ) (rho : I → ℝ) (i j : I) (hmax : ∀ u, rho u ≤ rho j) :
    (if i = j then 0 else m/2) ≤ ∑ u, |rho u - (if i=u then m/2 else 0)| := by
  classical
  by_cases h : i = j
  · simp only [h,↓reduceIte]; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let g := fun u => |rho u - (if i=u then m/2 else 0)|
  have hsum : g i + g j ≤ ∑ u, g u := by
    have hh := Finset.sum_le_univ_sum_of_nonneg (s:={i,j}) (fun u => abs_nonneg (rho u - (if i=u then m/2 else 0)))
    simpa [g,h] using hh
  have h₁ : m/2-rho i ≤ g i := by simpa [g] using (neg_le_abs (rho i-m/2))
  have h₂ : rho j ≤ g j := by simpa [g,h] using (le_abs_self (rho j))
  simp only [h,↓reduceIte]
  change _ ≤ ∑ u, g u
  linarith [hmax i]

/-- A partition of a finite probability space into equal model cells admits
a rounding that is constant on the original vertex fibers. -/
theorem round_weights [Nonempty I]
    (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (v : A → V) (p : A → I)
    (G : V → V → ℝ) (m e : ℝ) (hcell : ∀ i, ∑ x, (if p x=i then w x else 0) = m)
    (hc : ∀ S T, |rect w (fun x y => G (v x) (v y)-half (p x) (p y)) S T| ≤ e) :
    ∃ b : V → I, (m/2)*badWeight w p (fun x => b (v x)) ≤ (Fintype.card I : ℝ)*(2*e) := by
  classical
  let fiber := fun i => Finset.univ.filter fun x => p x = i
  let r := fun u i => ∑ y ∈ fiber i, w y * G u (v y)
  have hmass (i : I) : ∑ y ∈ fiber i, w y = m := by simpa [fiber,Finset.sum_filter] using hcell i
  have hrow (x : A) (i : I) :
      ∑ y ∈ fiber i, w y*(G (v x) (v y)-half (p x) (p y)) =
        r (v x) i - (if p x = i then m/2 else 0) := by
    simp only [mul_sub,Finset.sum_sub_distrib,r]
    congr 1
    calc
      _ = ∑ y ∈ fiber i, w y*half (p x) i := Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2])
      _ = _ := by rw [←Finset.sum_mul,hmass]; by_cases h : p x=i <;> (simp [half,h]; try ring)
  let err := fun x i => r (v x) i - (if p x = i then m/2 else 0)
  have herr (i : I) : ∑ x, w x * |err x i| ≤ 2*e := by
    have hh := total_abs (fun x => w x * err x i) e (fun S => by
      have ha := hc S (fiber i)
      simpa only [rect,hrow,err] using ha)
    simpa only [abs_mul,abs_of_nonneg (hw _)] using hh
  have hmax (u : V) : ∃ j, ∀ i, r u i ≤ r u j := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (r u) Finset.univ_nonempty
    exact ⟨j,fun i => hj i (Finset.mem_univ _)⟩
  let b := fun u => (hmax u).choose
  refine ⟨b,?_⟩
  have hpoint (x : A) := mul_le_mul_of_nonneg_left
      (point_error m (r (v x)) (p x) (b (v x)) (hmax (v x)).choose_spec) (hw x)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => hpoint x)
  have hleft (x : A) : w x * (if p x=b (v x) then 0 else m/2) =
      (m/2)*(if p x=b (v x) then 0 else w x) := by split <;> ring
  simp only [hleft,←Finset.mul_sum] at hh
  have hright (x : A) : w x*(∑ i, |err x i|) = ∑ i, w x*|err x i| := Finset.mul_sum ..
  change _ ≤ ∑ x, w x*(∑ i, |err x i|) at hh
  simp only [hright] at hh
  rw [Finset.sum_comm] at hh
  have hi := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => herr i)
  exact hh.trans (by simpa using hi)

end ClusterAnalysis.Transfer
