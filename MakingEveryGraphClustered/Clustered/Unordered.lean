import Clustered.Sum

/-! Counts on two- and three-element subsets. Each summand is taken once in
the order of the vertices in the list. The normalization results relate these
definitions to the ordered sums used in the counting identity. -/

namespace Clustered

def pairs (xs : List α) (f : α → α → Int) : Int :=
  match xs with
  | [] => 0
  | a :: tail => sum tail (f a) + pairs tail f

def triples (xs : List α) (f : α → α → α → Int) : Int :=
  match xs with
  | [] => 0
  | a :: tail => pairs tail (f a) + triples tail f

theorem ordered_two (xs : List α) (f : α → α → Int)
    (hs : ∀ x y, f x y = f y x) (hz : ∀ x, f x x = 0) :
    sum xs (fun x => sum xs (f x)) = 2 * pairs xs f := by
  induction xs with
  | nil => simp [pairs]
  | cons a xs ih =>
    have hc : sum xs (fun y => f y a) = sum xs (f a) :=
      sum_congr _ (fun y _ => hs y a)
    simp only [sum_cons, hz, sum_add, hc, ih, pairs]
    omega

theorem ordered_three (xs : List α) (f : α → α → α → Int)
    (h₁ : ∀ x y z, f x y z = f y x z)
    (h₂ : ∀ x y z, f x y z = f x z y) (hz : ∀ x y, f x x y = 0) :
    sum xs (fun x => sum xs (fun y => sum xs (f x y))) = 6 * triples xs f := by
  induction xs with
  | nil => simp [triples]
  | cons a xs ih =>
    have hd (x : α) : f a x a = 0 := (h₂ _ _ _).trans (hz _ _)
    have he (x : α) : f x a a = 0 := (h₁ _ _ _).trans (hd x)
    have hf (x y : α) : f a x y = f a y x := h₂ a x y
    have hg (x : α) : f a x x = 0 := (h₁ _ _ _).trans ((h₂ _ _ _).trans (hz _ _))
    have hsum := ordered_two xs (f a) hf hg
    have hsa (x : α) : sum xs (f x a) = sum xs (f a x) :=
      sum_congr _ (fun y _ => h₁ x a y)
    have hsb (x : α) : sum xs (fun y => f x y a) = sum xs (f a x) :=
      sum_congr _ (fun y _ => (h₂ x y a).trans (h₁ x a y))
    have haa : f a a = fun _ => 0 := funext (hz a)
    simp only [sum_cons, sum_add, haa, he, hsa, hsb, sum_zero, Int.zero_add,
      hsum, ih, triples]
    omega

theorem pairs_nonneg (xs : List α) (f : α → α → Int) (h : ∀ a b, 0 ≤ f a b) :
    0 ≤ pairs xs f := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a xs ih => exact Int.add_nonneg (sum_nonneg xs (fun b _ => h a b)) ih

theorem triples_nonneg (xs : List α) (f : α → α → α → Int)
    (h : ∀ a b c, 0 ≤ f a b c) : 0 ≤ triples xs f := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a xs ih => exact Int.add_nonneg (pairs_nonneg xs _ (h a)) ih

theorem mem_vertices (v : Fin n) : v ∈ List.finRange n := by
  have h : v.val < (List.finRange n).length := by simp
  have hm := List.getElem_mem (l := List.finRange n) h
  simpa using hm

theorem vertices_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [List.getElem_finRange]
  intro heq
  have := congrArg Fin.val heq
  change i = j at this
  omega

end Clustered
