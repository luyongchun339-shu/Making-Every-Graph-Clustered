import Clustered.QuarterBase
import Clustered.Runtime

/-! Rounding a quadratic form with zero diagonal to the corners of a box.
This converts lower bounds for the cost of making a subset a single block
into signed quadratic-form bounds on all bounded integer vectors. -/
namespace Clustered.Quarter

private def setAt [DecidableEq α] (f : α → Int) (a : α) (t : Int) (x : α) :=
  if x = a then t else f x

private theorem endpoints [DecidableEq α] (X : List α) (K : α → α → Int)
    (hk : ∀ x, K x x = 0) (f : α → Int) (a : α) (d : Int) :
    d * form X K f f =
      (d-f a)*form X K (setAt f a 0) (setAt f a 0) +
      f a * form X K (setAt f a d) (setAt f a d) := by
  unfold form sum₂
  simp only [← sum_mul_left, ← sum_add]
  apply sum_congr
  intro x _
  apply sum_congr
  intro y _
  by_cases hx : x = a <;> by_cases hy : y = a <;> simp_all [setAt] <;> grind only

private theorem round_subset [DecidableEq α] (X todo : List α) (K : α → α → Int)
    (hk : ∀ x, K x x = 0) (d : Int) (hd : 0 < d) (f : α → Int)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ d) :
    ∃ g : α → Int, form X K g g ≤ form X K f f ∧
      ∀ x, g x = 0 ∨ g x = d ∨ (x ∉ todo ∧ g x = f x) := by
  induction todo generalizing f with
  | nil => exact ⟨f,Int.le_refl _,fun _ => Or.inr (Or.inr ⟨by simp,rfl⟩)⟩
  | cons a todo ih =>
    let F₀ := form X K (setAt f a 0) (setAt f a 0)
    let F₁ := form X K (setAt f a d) (setAt f a d)
    let t := if F₀ ≤ F₁ then 0 else d
    have hchoice : form X K (setAt f a t) (setAt f a t) ≤ form X K f f := by
      have he := endpoints X K hk f a d
      change d * form X K f f = (d-f a)*F₀ + f a*F₁ at he
      have hh := hf a
      by_cases hu : F₀ ≤ F₁
      · simp only [t, if_pos hu]
        change F₀ ≤ _
        have hm := Int.mul_le_mul_of_nonneg_left hu hh.1
        apply Int.le_of_mul_le_mul_left (a := d) _ hd
        grind only
      · simp only [t, if_neg hu]
        change F₁ ≤ _
        have hm := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt (Int.lt_of_not_ge hu))
          (show 0 ≤ d-f a by omega)
        apply Int.le_of_mul_le_mul_left (a := d) _ hd
        grind only
    have ht : t = 0 ∨ t = d := by dsimp [t]; split <;> simp
    have hb (x : α) : 0 ≤ setAt f a t x ∧ setAt f a t x ≤ d := by
      by_cases e : x = a
      · rcases ht with ht | ht <;> simp [setAt,e,ht] <;> omega
      · simpa [setAt,e] using hf x
    obtain ⟨g,hg,hh⟩ := ih (setAt f a t) hb
    refine ⟨g,Int.le_trans hg hchoice,?_⟩
    intro x
    rcases hh x with h | h | ⟨hnot,hx⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases h : x = a
      · simp only [setAt,if_pos h] at hx
        rcases ht with he | he
        · exact Or.inl (hx.trans he)
        · exact Or.inr (Or.inl (hx.trans he))
      · exact Or.inr (Or.inr ⟨by simp [h,hnot],by simpa [setAt,h] using hx⟩)

theorem round_box [DecidableEq α] (X : List α) (hc : ∀ x, x ∈ X)
    (K : α → α → Int) (hk : ∀ x, K x x = 0) (d : Int) (hd : 0 ≤ d)
    (f : α → Int) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ d) :
    ∃ s : α → Bool, d*d*form X K (fun x => Cut.bit (s x)) (fun x => Cut.bit (s x)) ≤ form X K f f := by
  by_cases h : d = 0
  · subst d
    have hz : f = fun _ => 0 := funext fun x => by have := hf x; omega
    exact ⟨fun _ => false,by simp [hz,form,sum₂]⟩
  obtain ⟨g,hg,hu⟩ := round_subset X X K hk d (by omega) f hf
  let s := fun x => decide (g x = d)
  have he (x : α) : g x = d * Cut.bit (s x) := by
    rcases hu x with hx | hx | ⟨ha,_⟩
    · simp [s,hx,Ne.symm h]
    · simp [s,hx]
    · exact False.elim (ha (hc x))
  refine ⟨s, Int.le_trans ?_ hg⟩
  apply Int.le_of_eq
  unfold form sum₂
  simp only [← sum_mul_left]
  apply sum_congr
  intro x _
  apply sum_congr
  intro y _
  try dsimp only
  rw [he x,he y]
  grind only

private def off (G : Graph n) (x y : Fin n) : Int := if x = y then 0 else signed G x y

private theorem masked (G : Graph n) (s : Fin n → Bool) :
    2*((G.cost (fun x => if s x then 0 else x.val+1) : Int)-(G.cost Fin.val : Int)) =
    form (List.finRange n) (off G) (fun x => Cut.bit (s x)) (fun x => Cut.bit (s x)) := by
  let b : Partition n := fun x => if s x then 0 else x.val+1
  have h (x y : Fin n) : pairError G.edge b x y - pairError G.edge Fin.val x y =
      Cut.bit (s x)*off G x y*Cut.bit (s y) := by
    by_cases hxy : x = y
    · subst y; simp [off]
    · have hv : x.val ≠ y.val := fun e => hxy (Fin.ext e)
      have hr : y.val ≠ x.val := Ne.symm hv
      cases hx : s x <;> cases hy : s y <;> cases he : G.edge x y <;>
        simp_all [b,pairError,off,signed]
  have hS : sum₂ (List.finRange n) (fun x y => pairError G.edge b x y - pairError G.edge Fin.val x y) =
      form (List.finRange n) (off G) (fun x => Cut.bit (s x)) (fun x => Cut.bit (s x)) :=
    sum_congr _ (fun x _ => sum_congr _ (fun y _ => h x y))
  simp only [sum₂,sum_sub,G.ordered_cost] at hS
  change 2*((G.cost b : Int)-_) = _
  omega

private theorem signed_total (G : Graph n) :
    form (List.finRange n) (signed G) (fun _ => 1) (fun _ => 1) =
      (n:Int)^2-4*(G.cost Fin.val : Int) := by
  have he (x y : Fin n) : pairError G.edge Fin.val x y = Cut.bit (G.edge x y) := by
    by_cases h : x=y
    · subst y; simp [G.loopless]
    · have hv : x.val ≠ y.val := fun e => h (Fin.ext e)
      cases hg : G.edge x y <;> simp [hg,pairError,h,hv]
  have h := G.ordered_cost Fin.val
  have hfun (x : Fin n) : pairError G.edge Fin.val x = fun y => Cut.bit (G.edge x y) := funext (he x)
  simp only [hfun] at h
  simp only [form,sum₂,signed,Int.one_mul,Int.mul_one,sum_sub,sum_mul_left,sum_const,List.length_finRange]
  grind only

private theorem off_full_le (G : Graph n) (f : Fin n → Int) :
    form (List.finRange n) (off G) f f ≤ form (List.finRange n) (signed G) f f := by
  apply Cut.sum_mono
  intro x _
  apply Cut.sum_mono
  intro y _
  by_cases h : x = y
  · subst y
    simp [off,signed,G.loopless]
    by_cases hh : 0 ≤ f x
    · exact Int.mul_nonneg hh hh
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · simp [off,h]

theorem full_total_bounds (G : Graph n) :
    let A := (n:Int)^2-4*(G.tau:Int)
    let total := form (List.finRange n) (signed G) (fun _ => 1) (fun _ => 1)
    (-A ≤ total ∧ total ≤ A) := by
  dsimp only
  rw [signed_total]
  have h₀ := G.tau_le Fin.val
  have hm := masked G (fun _ => true)
  have h₁ := G.tau_le (fun x => if (fun _ : Fin n => true) x then 0 else x.val+1)
  have hf := off_full_le G (fun _ => 1)
  simp only [Cut.bit_true, ite_true] at hm
  change G.tau ≤ G.cost (fun _ => 0) at h₁
  rw [signed_total] at hf
  omega

theorem max_density_lower (G : Graph n) :
    Lower (List.finRange n) (signed G) (5*((n:Int)^2-4*(G.tau:Int))) := by
  let X := List.finRange n
  let A := (n:Int)^2-4*(G.tau:Int)
  let e := (G.cost Fin.val : Int)
  have hA := full_total_bounds G
  have hA' : -( (n:Int)^2 - 4*(G.tau:Int)) ≤ (n:Int)^2 - 4*e := by
    simpa only [signed_total] using hA.1
  have ec : 2*(e-(G.tau:Int)) ≤ A := by dsimp [A]; omega
  have hl (d : Int) (hd : 0 ≤ d) (f : Fin n → Int) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ d) :
      -(d*d*A) ≤ form X (signed G) f f := by
    obtain ⟨s,hs⟩ := round_box X mem_vertices (off G) (fun x => by simp [off]) d hd f hf
    have hm := masked G s
    have ht := G.tau_le (fun x => if s x then 0 else x.val+1)
    have hlow : -A ≤ form X (off G) (fun x => Cut.bit (s x)) (fun x => Cut.bit (s x)) := by
      dsimp [X]; change 2*((G.cost _ : Int)-e)=_ at hm; omega
    have ha := Int.mul_le_mul_of_nonneg_left hlow (Int.mul_nonneg hd hd)
    rw [Int.mul_neg] at ha
    exact Int.le_trans (Int.le_trans ha hs) (off_full_le G f)
  intro d hd f hf
  have hplus := hl (2*d) (by omega) (fun x => d+f x) (fun x => by  have := hf x; omega)
  have hminus := hl (2*d) (by omega) (fun x => d-f x) (fun x => by  have := hf x; omega)
  have hp := form_perturb X (signed G) (signed_symm G) (fun _ => 1) f d (-1)
  have hm := form_perturb X (signed G) (signed_symm G) (fun _ => 1) f d 1
  simp only [Int.mul_one, Int.neg_one_mul, Int.one_mul, Int.sub_neg] at hp hm
  rw [hp] at hplus
  rw [hm] at hminus
  have hU := Int.mul_le_mul_of_nonneg_left hA.2 (Int.mul_nonneg hd hd)
  change d*d*form X (signed G) (fun _ => 1) (fun _ => 1) ≤ d*d*A at hU
  change -(d*d*(5*A)) ≤ _
  grind only

end Clustered.Quarter
