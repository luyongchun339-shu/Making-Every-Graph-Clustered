import Clustered.Global

/-! Reindexing a finite construction by `Fin n` and counting paths by their
center. These lemmas allow examples built on an algebraic vertex set to be used
in the same graph theorems as the local-search algorithm. -/
namespace Clustered

theorem sum_map_index (xs : List α) (t : α → β) (f : β → Int) :
    sum (xs.map t) f = sum xs (fun x => f (t x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem sum_reindex (xs : List α) (f : α → Int) :
    sum (List.finRange xs.length) (fun i => f xs[i]) = sum xs f := by
  rw [← sum_map_index]
  have hm : (List.finRange xs.length).map (fun i => xs[i]) = xs := by
    apply List.ext_getElem <;> simp
  rw [hm]

theorem sum₂_reindex (xs : List α) (f : α → α → Int) :
    sum₂ (List.finRange xs.length) (fun i j => f xs[i] xs[j]) = sum₂ xs f := by
  simp only [sum₂, sum_reindex]
  exact sum_reindex xs (fun x => sum xs (f x))

theorem sum₃_reindex (xs : List α) (f : α → α → α → Int) :
    sum₃ (List.finRange xs.length) (fun i j k => f xs[i] xs[j] xs[k]) = sum₃ xs f := by
  simp only [sum₃, sum₂_reindex]
  exact sum_reindex xs (fun x => sum₂ xs (f x))

theorem get_injective_nodup (xs : List α) (hu : xs.Nodup) (a b : Fin xs.length)
    (he : xs[a] = xs[b]) : a = b := by
  have hp := List.pairwise_iff_getElem.mp hu
  apply Fin.ext
  by_cases h : a.val < b.val
  · exact False.elim (hp a.val b.val a.isLt b.isLt h he)
  · by_cases h' : b.val < a.val
    · exact False.elim (hp b.val a.val b.isLt a.isLt h' he.symm)
    · omega

def Graph.ofList (xs : List α) (edge : α → α → Bool)
    (hs : ∀ x y, edge x y = edge y x) (hl : ∀ x, edge x x = false) : Graph xs.length where
  edge i j := edge xs[i] xs[j]
  symm i j := hs xs[i] xs[j]
  loopless i := hl xs[i]

/-- Extend a labelling of the positions to the original vertex type. Its value
off the list has no effect on any sum. -/
noncomputable def liftLabels (xs : List α) (b : Partition xs.length) (x : α) : Nat := by
  classical
  exact if h : ∃ i : Fin xs.length, xs[i] = x then b h.choose else 0

theorem liftLabels_get (xs : List α) (hu : xs.Nodup) (b : Partition xs.length) (i : Fin xs.length) :
    liftLabels xs b xs[i] = b i := by
  classical
  have h : ∃ j : Fin xs.length, xs[j] = xs[i] := ⟨i,rfl⟩
  simp only [liftLabels, dif_pos h]
  rw [get_injective_nodup xs hu _ _ h.choose_spec]

theorem Graph.ofList_cost [DecidableEq α] (xs : List α) (hu : xs.Nodup)
    (e : α → α → Bool) (hs hl) (b : Partition xs.length) :
    2 * ((Graph.ofList xs e hs hl).cost b : Int) = sum₂ xs (pairError e (liftLabels xs b)) := by
  rw [← (Graph.ofList xs e hs hl).ordered_cost b, ← sum₂_reindex]
  apply sum_congr
  intro i _
  apply sum_congr
  intro j _
  have hh : xs[i] = xs[j] ↔ i = j := ⟨get_injective_nodup xs hu i j, fun h => h ▸ rfl⟩
  simp only [pairError, Graph.ofList, liftLabels_get xs hu, hh]
  split <;> simp_all

theorem Graph.ofList_paths [DecidableEq α] (xs : List α) (hu : xs.Nodup)
    (e : α → α → Bool) (hs hl) :
    6 * ((Graph.ofList xs e hs hl).paths : Int) = sum₃ xs (p3 e) := by
  rw [← (Graph.ofList xs e hs hl).ordered_paths, ← sum₃_reindex]
  apply sum₃_congr
  intro i _ j _ k _
  have hh (u v : Fin xs.length) : xs[u] = xs[v] ↔ u = v :=
    ⟨get_injective_nodup xs hu u v, fun h => h ▸ rfl⟩
  simp only [p3, Graph.ofList, hh]
  split <;> simp_all

def pathCenter (edge : α → α → Bool) (v x y : α) : Int :=
  if edge v x && edge v y && !(edge x y) then 1 else 0

theorem ordered_paths_le_centers [DecidableEq α] (xs : List α) (e : α → α → Bool)
    (hs : ∀ x y, e x y = e y x) :
    sum₃ xs (p3 e) ≤ 3 * sum₃ xs (pathCenter e) := by
  have hh (x y z : α) : p3 e x y z ≤ pathCenter e x y z + pathCenter e y z x + pathCenter e z x y := by
    simp only [p3, pathCenter, hs x z, hs y x, hs z y]
    split <;> cases h₁ : e x y <;> cases h₂ : e y z <;> cases h₃ : e z x <;> decide
  have hsum := sum_nonneg xs (f := fun x => sum xs (fun y => sum xs (fun z =>
    pathCenter e x y z + pathCenter e y z x + pathCenter e z x y - p3 e x y z)))
    (fun x _ => sum_nonneg xs (fun y _ => sum_nonneg xs (fun z _ => Int.sub_nonneg_of_le (hh x y z))))
  have ha := sum₃_rotate xs (pathCenter e)
  have hb := sum₃_rotate xs (fun x y z => pathCenter e y z x)
  simp only [sum₃, sum₂, sum_sub, sum_add] at hsum ha hb ⊢
  omega

end Clustered
