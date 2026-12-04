import Clustered.Global
import Clustered.Descent

/-! Executable deterministic local search. Labels are stored in vectors and
compressed to representatives before the next step so the integers representing
labels have bounded size. The search reports the actual numbers of successful
updates and candidate inspections. -/

namespace Clustered

def candidates (n : Nat) : List (Fin n × Op) :=
  (List.finRange n).flatMap fun v => [(v,.newBlock), (v,.join), (v,.split), (v,.single)]

theorem mem_candidates (v : Fin n) (op : Op) : (v,op) ∈ candidates n := by
  apply List.mem_flatMap.mpr
  refine ⟨v, mem_vertices v, ?_⟩
  cases op <;> simp

theorem candidates_length (n : Nat) : (candidates n).length = 4*n := by
  have h (xs : List (Fin n)) : (xs.flatMap fun v =>
    [(v,Op.newBlock),(v,.join),(v,.split),(v,.single)]).length = 4*xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih, Nat.mul_add]
  simpa [candidates] using h (List.finRange n)

def firstInBlock (b : Vector Nat n) (v : Fin n) : Fin n :=
  ((List.finRange n).find? (fun u => b[u] == b[v])).getD v

theorem firstInBlock_label (b : Vector Nat n) (v : Fin n) : b[firstInBlock b v] = b[v] := by
  change b.get (((List.finRange n).find? (fun u => b[u] == b[v])).getD v) = b.get v
  cases he : (List.finRange n).find? (fun u => b[u] == b[v]) with
  | none => rfl
  | some u =>
    change b[u] = b[v]
    have hh := List.find?_some (p := fun i => b[i] == b[v]) he
    exact beq_iff_eq.mp hh

theorem firstInBlock_eq (b : Vector Nat n) (v w : Fin n) :
    firstInBlock b v = firstInBlock b w ↔ b[v] = b[w] := by
  constructor
  · intro he
    exact (firstInBlock_label b v).symm.trans ((congrArg (fun i : Fin n => b[i]) he).trans
      (firstInBlock_label b w))
  · intro he
    have hn : (List.finRange n).find? (fun u => b[u] == b[w]) ≠ none := by
      intro h
      have hh := List.find?_eq_none.mp h w (mem_vertices w)
      simp at hh
    unfold firstInBlock
    simp only [he]
    cases h : (List.finRange n).find? (fun u => b[u] == b[w]) with
    | none => contradiction
    | some _ => rfl

/-- Materialize the moved labels once, then give each fibre the name of its
first vertex. All labels stored across rounds lie below `n`. -/
def update (G : Graph n) (b : Vector Nat n) (a : Fin n × Op) : Vector Nat n :=
  let raw := Vector.ofFn (move G.edge (fun i => b[i]) a.2 a.1)
  Vector.ofFn (fun i => (firstInBlock raw i).val)

def vectorCost (G : Graph n) (b : Vector Nat n) := G.cost (fun i => b[i])

theorem update_cost (G : Graph n) (b : Vector Nat n) (v : Fin n) (op : Op) :
    vectorCost G (update G b (v,op)) = G.cost (move G.edge (fun i => b[i]) op v) := by
  let f := move G.edge (fun i => b[i]) op v
  have he (i j : Fin n) : (update G b (v,op))[i] = (update G b (v,op))[j] ↔ f i = f j := by
    simpa [update, f, Fin.ext_iff] using firstInBlock_eq (Vector.ofFn f) i j
  have hp (i j : Fin n) : pairError G.edge (fun x => (update G b (v,op))[x]) i j =
      pairError G.edge f i j := by simp only [pairError, he]
  change (pairs _ _).toNat = (pairs _ _).toNat
  rw [show pairError G.edge (fun x => (update G b (v,op))[x]) = pairError G.edge f from
    funext (fun i => funext (hp i))]

def singletonLabels (n : Nat) : Vector Nat n := Vector.ofFn Fin.val

/-- Edge count on unordered distinct pairs. -/
def Graph.edges (G : Graph n) : Nat :=
  (pairs (List.finRange n) (fun x y => if G.edge x y then 1 else 0)).toNat

theorem singleton_cost (G : Graph n) : vectorCost G (singletonLabels n) = G.edges := by
  have eqp (x y : Fin n) : pairError G.edge (fun i => (singletonLabels n)[i]) x y =
      (if G.edge x y then 1 else 0) := by
    by_cases h : x = y
    · subst y; simp [G.loopless]
    · have hv : x.val ≠ y.val := fun e => h (Fin.ext e)
      cases he : G.edge x y <;> simp [pairError, h, he, singletonLabels, hv]
  unfold vectorCost Graph.cost Graph.edges
  rw [show pairError G.edge (fun i => (singletonLabels n)[i]) = _ from funext
      (fun x => funext (eqp x))]

def Graph.solve (G : Graph n) : Search.Result (Vector Nat n) :=
  Search.descend (candidates n) (vectorCost G) (update G) G.edges (singletonLabels n)

theorem Graph.solve_spec (G : Graph n) :
    G.LocalOptimal (fun i => G.solve.state[i]) ∧
    vectorCost G G.solve.state + G.solve.updates ≤ G.edges ∧
    G.solve.inspected ≤ (G.solve.updates + 1) * (4*n) := by
  have hs := Search.descend_spec (candidates n) (vectorCost G) (update G)
    G.edges (singletonLabels n) (by simp only [singleton_cost, Nat.le_refl])
  change (∀ a ∈ candidates n, vectorCost G G.solve.state ≤ vectorCost G (update G G.solve.state a)) ∧
    vectorCost G G.solve.state + G.solve.updates ≤ vectorCost G (singletonLabels n) ∧
    G.solve.inspected ≤ (G.solve.updates + 1) * (candidates n).length at hs
  simp only [singleton_cost, candidates_length] at hs
  refine ⟨?_,hs.2⟩
  intro v op
  change vectorCost G G.solve.state ≤ _
  simpa only [update_cost] using hs.1 (v,op) (mem_candidates v op)

theorem Graph.solve_bound (G : Graph n) : vectorCost G G.solve.state ^ 2 ≤ n * G.paths :=
  G.local_bound _ G.solve_spec.1

end Clustered
