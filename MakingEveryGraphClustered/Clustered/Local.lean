import Std

/-! The four actual relabellings of the partition and their signed contribution
on an ordered triple. A block may be named by any element of a decidable type.
All counts are integers so a change in cost may be negative. -/
namespace Clustered

variable {V B : Type} [DecidableEq V] [DecidableEq B]

/-- Error of the pair in the cluster graph defined by the fibres of `block`. -/
def pairError (edge : V → V → Bool) (block : V → B) (x y : V) : Int :=
  if x = y then 0 else if edge x y = decide (block x = block y) then 0 else 1

def insideError (edge : V → V → Bool) (block : V → B) (x y : V) : Int :=
  if block x = block y then pairError edge block x y else 0

def diagonalError (edge : V → V → Bool) (block : V → B) (v x y : V) : Int :=
  if x = y then insideError edge block v x else 0

/-- Indicator of exactly two present edges in a triple of distinct vertices. -/
def p3 (edge : V → V → Bool) (v x y : V) : Int :=
  if v = x ∨ x = y ∨ y = v then 0 else
    if (edge v x).toNat + (edge x y).toNat + (edge y v).toNat = 2 then 1 else 0

@[simp] theorem pairError_self (edge : V → V → Bool) (block : V → B) (x : V) :
    pairError edge block x x = 0 := by simp [pairError]

theorem pairError_nonneg (edge : V → V → Bool) (block : V → B) (x y : V) :
    0 ≤ pairError edge block x y := by
  unfold pairError
  split <;> first | decide | (split <;> decide)

theorem pairError_symm (edge : V → V → Bool) (block : V → B)
    (hs : ∀ a b, edge a b = edge b a) (x y : V) :
    pairError edge block x y = pairError edge block y x := by
  simp only [pairError, hs x y, eq_comm (a := x) (b := y), eq_comm (a := block x) (b := block y)]

theorem insideError_nonneg (edge : V → V → Bool) (block : V → B) (x y : V) :
    0 ≤ insideError edge block x y := by
  unfold insideError
  split <;> simp [pairError_nonneg]

@[simp] theorem p3_first_eq (edge : V → V → Bool) (x y : V) :
    p3 edge x x y = 0 := by simp [p3]
@[simp] theorem p3_last_eq (edge : V → V → Bool) (x y : V) :
    p3 edge x y y = 0 := by simp [p3]
@[simp] theorem p3_outer_eq (edge : V → V → Bool) (x y : V) :
    p3 edge x y x = 0 := by simp [p3]

theorem p3_swap12 (edge : V → V → Bool) (hs : ∀ a b, edge a b = edge b a) (v x y : V) :
    p3 edge v x y = p3 edge x v y := by
  simp only [p3, hs x v, hs y x, hs y v, eq_comm (a := x) (b := v),
    eq_comm (a := y) (b := x), eq_comm (a := y) (b := v), or_comm,
    Nat.add_comm, Nat.add_left_comm]

theorem p3_swap23 (edge : V → V → Bool) (hs : ∀ a b, edge a b = edge b a) (v x y : V) :
    p3 edge v x y = p3 edge v y x := by
  simp only [p3, hs x v, hs y x, hs y v, eq_comm (a := x) (b := v),
    eq_comm (a := y) (b := x), eq_comm (a := y) (b := v), or_comm, or_left_comm,
    Nat.add_comm, Nat.add_left_comm]

inductive Op where
  | newBlock | join | split | single
  deriving DecidableEq, Repr

inductive MoveLabel (V B : Type) where
  | old (b : B)
  | fresh
  | split (b : B)
  | singleton (x : V)
  deriving DecidableEq, Repr

/-- Operations O1--O4 on the fibres. The fresh, split and singleton labels are
disjoint from all original labels. Empty fibres play no role. -/
def blockAfter (edge : V → V → Bool) (block : V → B) (op : Op) (v x : V) : MoveLabel V B :=
  let outside := decide (block x ≠ block v) && edge v x
  match op with
  | .newBlock => if outside then .fresh else .old (block x)
  | .join => .old (if outside then block v else block x)
  | .split => if outside then .split (block x) else .old (block x)
  | .single => if x ≠ v ∧ block x = block v ∧ edge v x = false
               then .singleton x else .old (block x)

/-- Concrete natural-number names for the relabelled fibres on `Fin n`. -/
def encodeMove {n : Nat} : MoveLabel (Fin n) Nat → Nat
  | .old b       => 4*b
  | .fresh       => 1
  | .split b     => 4*b+2
  | .singleton x => 4*x.val+3

theorem encodeMove_injective {n : Nat} {a b : MoveLabel (Fin n) Nat}
    (h : encodeMove a = encodeMove b) : a = b := by
  cases a <;> cases b <;> simp_all [encodeMove] <;> try omega

def move {n : Nat} (edge : Fin n → Fin n → Bool) (block : Fin n → Nat) (op : Op)
    (v x : Fin n) : Nat := encodeMove (blockAfter edge block op v x)

theorem move_pairError {n : Nat} (edge : Fin n → Fin n → Bool) (block : Fin n → Nat)
    (op : Op) (v x y : Fin n) :
    pairError edge (move edge block op v) x y = pairError edge (blockAfter edge block op v) x y := by
  have h : move edge block op v x = move edge block op v y ↔
      blockAfter edge block op v x = blockAfter edge block op v y :=
    ⟨encodeMove_injective, congrArg encodeMove⟩
  simp only [pairError, h]

def pairChange (edge : V → V → Bool) (block : V → B) (op : Op) (v x y : V) : Int :=
  pairError edge (blockAfter edge block op v) x y - pairError edge block x y

def weightedChange (edge : V → V → Bool) (block : V → B) (v x y : V) : Int :=
  pairChange edge block .newBlock v x y + pairChange edge block .join v x y +
    pairChange edge block .split v x y + 2 * pairChange edge block .single v x y

set_option maxHeartbeats 12000000 in
/-- Ordered-triple identity, including triples with repeated vertices. Their
contribution on summation is the inside-block term in Lemma 2.1. -/
theorem localAccounting (edge : V → V → Bool) (block : V → B)
    (symm : ∀ a b, edge a b = edge b a) (loops : ∀ a, edge a a = false) (v x y : V) :
    weightedChange edge block v x y + weightedChange edge block x y v +
      weightedChange edge block y v x +
    2 * (pairError edge block v x * pairError edge block v y +
      pairError edge block x y * pairError edge block x v +
      pairError edge block y v * pairError edge block y x) +
    2 * (diagonalError edge block v x y + diagonalError edge block x y v +
      diagonalError edge block y v x) = 4 * p3 edge v x y := by
  by_cases hvx : v = x
  · subst x
    by_cases hvy : v = y
    · subst y
      simp [weightedChange, pairChange, diagonalError, insideError]
    · have hyv := Ne.symm hvy
      have es := symm y v
      by_cases h : block v = block y <;> cases e : edge v y <;>
        simp [weightedChange, pairChange, pairError, insideError, diagonalError, blockAfter,
          loops, es, e, hvy, hyv, eq_comm (a := block y) (b := block v), h]
  by_cases hxy : x = y
  · subst y
    have hxv := Ne.symm hvx
    have es := symm x v
    by_cases h : block v = block x <;> cases e : edge v x <;>
      simp [weightedChange, pairChange, pairError, insideError, diagonalError, blockAfter,
        loops, es, e, hvx, hxv, eq_comm (a := block x) (b := block v), h]
  by_cases hyv : y = v
  · subst y
    have hxv := Ne.symm hvx
    have es := symm x v
    by_cases h : block v = block x <;> cases e : edge v x <;>
      simp [weightedChange, pairChange, pairError, insideError, diagonalError, blockAfter,
        loops, es, e, hvx, hxv, eq_comm (a := block x) (b := block v), h]
  have hxv := Ne.symm hvx
  have hyx := Ne.symm hxy
  have hvy := Ne.symm hyv
  have es₁ := symm x v
  have es₂ := symm y x
  have es₃ := symm y v
  by_cases l₁ : block v = block x <;> by_cases l₂ : block x = block y <;>
    by_cases l₃ : block v = block y <;>
    cases e₁ : edge v x <;> cases e₂ : edge x y <;> cases e₃ : edge v y <;>
    simp [weightedChange, pairChange, pairError, diagonalError, blockAfter, p3,
      es₁, es₂, es₃, e₁, e₂, e₃, hvx, hxv, hvy, hyv, hxy, hyx,
      eq_comm (a := block x) (b := block v), eq_comm (a := block y) (b := block x),
      eq_comm (a := block y) (b := block v), l₁, l₂, l₃] <;> try simp_all

end Clustered
