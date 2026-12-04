import Clustered.Counting
import Clustered.Graph

/-! The finite counting identity, its equality data, and the edit-distance
bound for every finite simple graph. -/
namespace Clustered

variable {V B : Type} [DecidableEq V] [DecidableEq B]

theorem globalAccounting (xs : List V) (hxs : xs.Nodup)
    (edge : V → V → Bool) (block : V → B)
    (hs : ∀ x y, edge x y = edge y x) (hl : ∀ x, edge x x = false) :
    3 * sum₃ xs (weightedChange edge block) +
      6 * sum xs (fun x => sum xs (pairError edge block x) * sum xs (pairError edge block x)) +
      6 * sum₂ xs (insideError edge block) = 4 * sum₃ xs (p3 edge) :=
  sum_accounting xs hxs _ _ _ _ (localAccounting edge block hs hl)

theorem sum₂_weightedChange (xs : List V) (edge : V → V → Bool) (block : V → B) (v : V) :
    sum₂ xs (weightedChange edge block v) = sum₂ xs (pairChange edge block .newBlock v) +
      sum₂ xs (pairChange edge block .join v) + sum₂ xs (pairChange edge block .split v) +
      2 * sum₂ xs (pairChange edge block .single v) := by
  change sum₂ xs (fun x y => _ + _ + _ + 2 * _) = _
  simp only [sum₂, sum_add, sum_mul_left]

private theorem weighted_nonneg (xs : List V) (edge : V → V → Bool) (block : V → B)
    (hop : ∀ v ∈ xs, ∀ op, 0 ≤ sum₂ xs (pairChange edge block op v)) :
    ∀ v ∈ xs, 0 ≤ sum₂ xs (weightedChange edge block v) := by
  intro v hv
  rw [sum₂_weightedChange]
  have h₁ := hop v hv .newBlock
  have h₂ := hop v hv .join
  have h₃ := hop v hv .split
  have h₄ := hop v hv .single
  omega

private theorem total_inside_nonneg (xs : List V) (edge : V → V → Bool) (block : V → B) :
    0 ≤ sum₂ xs (insideError edge block) :=
  sum_nonneg xs (fun x _ => sum_nonneg xs (fun y _ => insideError_nonneg edge block x y))

theorem orderedPartitionBound (xs : List V) (hxs : xs.Nodup)
    (edge : V → V → Bool) (block : V → B)
    (hs : ∀ x y, edge x y = edge y x) (hl : ∀ x, edge x x = false)
    (hop : ∀ v ∈ xs, ∀ op, 0 ≤ sum₂ xs (pairChange edge block op v)) :
    3 * sum₂ xs (pairError edge block) * sum₂ xs (pairError edge block) ≤
      2 * (xs.length : Int) * sum₃ xs (p3 edge) :=
  orderedLocalBound xs _ _ _ _ (globalAccounting xs hxs edge block hs hl)
    (sum_nonneg xs (weighted_nonneg xs edge block hop)) (total_inside_nonneg xs edge block)

theorem orderedEqualityPointwise (xs : List V) (hxs : xs.Nodup) (hn : 0 < xs.length)
    (edge : V → V → Bool) (block : V → B)
    (hs : ∀ x y, edge x y = edge y x) (hl : ∀ x, edge x x = false)
    (hop : ∀ v ∈ xs, ∀ op, 0 ≤ sum₂ xs (pairChange edge block op v))
    (heq : 3 * sum₂ xs (pairError edge block) * sum₂ xs (pairError edge block) =
      2 * (xs.length : Int) * sum₃ xs (p3 edge)) :
    (∀ x ∈ xs, ∀ y ∈ xs, insideError edge block x y = 0) ∧
      (∀ v ∈ xs, ∀ op, sum₂ xs (pairChange edge block op v) = 0) := by
  have hweight := weighted_nonneg xs edge block hop
  obtain ⟨hw, hu, _⟩ := orderedEquality xs hn _ _ _ _
    (globalAccounting xs hxs edge block hs hl) (sum_nonneg xs hweight)
    (total_inside_nonneg xs edge block) heq
  constructor
  · intro x hx y hy
    have hrow (z : V) : 0 ≤ sum xs (insideError edge block z) :=
      sum_nonneg xs (fun k _ => insideError_nonneg edge block z k)
    have hx' := le_sum_of_mem xs (f := fun z => sum xs (insideError edge block z))
      (fun z _ => hrow z) hx
    change sum xs (insideError edge block x) ≤ sum₂ xs (insideError edge block) at hx'
    have hy' := le_sum_of_mem xs (f := insideError edge block x)
      (fun k _ => insideError_nonneg edge block x k) hy
    have := insideError_nonneg edge block x y
    omega
  · intro v hv op
    have hh := le_sum_of_mem xs (f := fun z => sum₂ xs (weightedChange edge block z)) hweight hv
    change sum₂ xs (weightedChange edge block v) ≤ sum₃ xs (weightedChange edge block) at hh
    rw [sum₂_weightedChange] at hh
    have h₁ := hop v hv .newBlock
    have h₂ := hop v hv .join
    have h₃ := hop v hv .split
    have h₄ := hop v hv .single
    cases op <;> omega

/-- An operation changes the ordered sum by twice its change of ordinary cost. -/
theorem Graph.sum₂_pairChange (G : Graph n) (b : Partition n) (op : Op) (v : Fin n) :
    sum₂ (List.finRange n) (pairChange G.edge b op v) =
      2 * ((G.cost (move G.edge b op v) : Int) - (G.cost b : Int)) := by
  let xs := List.finRange n
  have h (x y : Fin n) := move_pairError G.edge b op v x y
  change sum₂ xs (fun x y => pairError G.edge (blockAfter G.edge b op v) x y - pairError G.edge b x y) = _
  simp only [← h, sum₂, sum_sub, xs, G.ordered_cost]
  omega

private theorem Graph.local_changes (G : Graph n) (b : Partition n) (hl : G.LocalOptimal b) :
    ∀ v ∈ List.finRange n, ∀ op, 0 ≤ sum₂ (List.finRange n) (pairChange G.edge b op v) := by
  intro v _ op
  rw [G.sum₂_pairChange]
  have := hl v op
  omega

theorem Graph.local_bound (G : Graph n) (b : Partition n) (h : G.LocalOptimal b) :
    G.cost b ^ 2 ≤ n * G.paths := by
  have hm := orderedPartitionBound (List.finRange n) (vertices_nodup n) G.edge b
    G.symm G.loopless (G.local_changes b h)
  simp only [sum₂, sum₃, G.ordered_cost, G.ordered_paths, List.length_finRange] at hm
  have hh : ((G.cost b ^ 2 : Nat) : Int) ≤ ((n * G.paths : Nat) : Int) := by
    simp only [Int.natCast_pow, Int.natCast_mul, Int.pow_succ, Int.pow_zero, Int.one_mul]
    grind
  omega

theorem Graph.tau_bound (G : Graph n) : G.tau ^ 2 ≤ n * G.paths :=
  G.local_bound G.optimum G.optimum_local

theorem Graph.equality_data (G : Graph n) (b : Partition n) (hn : 0 < n)
    (hl : G.LocalOptimal b) (he : G.cost b ^ 2 = n * G.paths) :
    (∀ x y, insideError G.edge b x y = 0) ∧
      (∀ v op, sum₂ (List.finRange n) (pairChange G.edge b op v) = 0) := by
  have he' := congrArg Int.ofNat he
  have heq : 3 * sum₂ (List.finRange n) (pairError G.edge b) * sum₂ (List.finRange n) (pairError G.edge b) =
      2 * ((List.finRange n).length : Int) * sum₃ (List.finRange n) (p3 G.edge) := by
    simp only [sum₃, sum₂, G.ordered_cost, G.ordered_paths, List.length_finRange]
    change ((G.cost b ^ 2 : Nat) : Int) = ((n * G.paths : Nat) : Int) at he'
    simp only [Int.natCast_pow, Int.natCast_mul] at he'
    grind
  obtain ⟨hi, ho⟩ := orderedEqualityPointwise (List.finRange n) (vertices_nodup n) (by simpa using hn)
    G.edge b G.symm G.loopless (G.local_changes b hl) heq
  exact ⟨fun x y => hi x (mem_vertices x) y (mem_vertices y), fun v => ho v (mem_vertices v)⟩

end Clustered
