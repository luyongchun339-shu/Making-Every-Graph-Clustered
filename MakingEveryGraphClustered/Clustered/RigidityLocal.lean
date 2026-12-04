import Clustered.Local

/-! Pointwise consequences of equality in the finite bound. -/
namespace Clustered

variable {V B : Type} [DecidableEq V] [DecidableEq B]
variable {edge : V → V → Bool} {block : V → B}

/-- If no disagreement is internal, each part is a clique. -/
theorem within_edge (hIn : ∀ x y, insideError edge block x y = 0)
    {x y : V} (hxy : x ≠ y) (hb : block x = block y) : edge x y = true := by
  have h := hIn x y
  cases e : edge x y <;> simp_all [insideError, pairError]

/-- Splitting cliques can only increase the edit cost, pair by pair. -/
theorem split_nonneg (hIn : ∀ x y, insideError edge block x y = 0) (v x y : V) :
    0 ≤ pairChange edge block .split v x y := by
  by_cases hv : x = y
  · subst y; simp [pairChange]
  by_cases hb : block x = block y
  · have he := within_edge hIn hv hb
    simp [pairChange, pairError, hv, hb, he]
    split <;> decide
  · unfold pairChange
    have ht : blockAfter edge block .split v x ≠ blockAfter edge block .split v y := by
      simp only [blockAfter]
      split <;> split <;> simp [hb]
    simp [pairError, ht, hb]

/-- When all splitting changes vanish and all parts are cliques, an outside
vertex is adjacent to all or none of each part. -/
theorem uniform_on_block (hIn : ∀ x y, insideError edge block x y = 0)
    (hSplit : ∀ v x y, pairChange edge block .split v x y = 0)
    (v x y : V) (hout : block x ≠ block v) (hb : block x = block y) :
    edge v x = edge v y := by
  by_cases hxy : x = y
  · subst y; rfl
  have hy : block y ≠ block v := hb ▸ hout
  have h := hSplit v x y
  have he := within_edge hIn hxy hb
  cases ex : edge v x <;> cases ey : edge v y <;>
    simp_all [pairChange, pairError, blockAfter]

/-- Every external neighbor of v is complete to its original block C_v. -/
theorem external_complete (hs : ∀ a b, edge a b = edge b a)
    (hIn : ∀ x y, insideError edge block x y = 0)
    (hSplit : ∀ v x y, pairChange edge block .split v x y = 0)
    (v a b : V) (hout : block a ≠ block v) (ha : edge v a = true)
    (hb : block b = block v) : edge a b = true := by
  rw [← uniform_on_block hIn hSplit a v b (Ne.symm hout) hb.symm, hs a v, ha]

/-- Merging the gathered block into C_v never increases cost relative to O1
if all cross pairs between them are edges. -/
theorem join_le_new (hs : ∀ a b, edge a b = edge b a) (v x y : V)
    (hComplete : ∀ a b, block a ≠ block v → edge v a = true → block b = block v →
       edge a b = true) :
    pairChange edge block .join v x y ≤ pairChange edge block .newBlock v x y := by
  by_cases hxy : x = y
  · subst y; simp [pairChange]
  by_cases hx : block x = block v <;> by_cases hy : block y = block v
  · simp [pairChange, pairError, blockAfter, hx, hy]
  · cases ey : edge v y
    · simp [pairChange, pairError, blockAfter, hx, hy, ey]
    · have he := (hs y x).symm.trans (hComplete y x hy ey hx)
      simp [pairChange, pairError, blockAfter, hx, hy, ey, he, hxy, Ne.symm hy]
  · cases ex : edge v x
    · simp [pairChange, pairError, blockAfter, hx, hy, ex]
    · have he := hComplete x y hx ex hy
      simp [pairChange, pairError, blockAfter, hx, hy, ex, he, hxy]
  · cases ex : edge v x <;> cases ey : edge v y <;>
      simp [pairChange, pairError, blockAfter, hx, hy, ex, ey, Ne.symm hy]

/-- On the pair from the center to an external neighbor, O2 saves one more
edit than O1. -/
theorem join_lt_new_incident (v x : V) (hout : block x ≠ block v)
    (he : edge v x = true) :
    pairChange edge block .join v v x < pairChange edge block .newBlock v v x := by
  have hne : v ≠ x := fun h => hout (congrArg block h.symm)
  simp [pairChange, pairError, blockAfter, hout, Ne.symm hout, he, hne]

end Clustered
