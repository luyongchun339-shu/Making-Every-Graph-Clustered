import Clustered.Runtime

/-! Instrumented local search for the random-access graph model. The count
records graph/label probes, materialized vector entries and elementary scan
decisions. It does not attempt to model the Lean interpreter or allocator.
The two executions return exactly the same state and search statistics. -/

namespace Clustered.Probes

def find (test : α → Bool) : List α → Option α × Nat
  | [] => (none, 0)
  | x :: xs => if test x then (some x, 1) else
      let rest := find test xs
      (rest.1, 1 + rest.2)

theorem find_spec (xs : List α) (test : α → Bool) :
    (find test xs).1 = xs.find? test ∧ (find test xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [find]
  | cons x xs ih =>
    cases h : test x <;> simp_all [find, List.find?] <;> omega

def sumN (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: xs => f x + sumN xs f

theorem sumN_le (xs : List α) (f : α → Nat) (c : Nat) (hc : ∀ x, f x ≤ c) :
    sumN xs f ≤ xs.length*c := by
  induction xs with
  | nil => simp [sumN]
  | cons x xs ih =>
    have := hc x
    simp only [sumN, List.length_cons, Nat.succ_mul]
    omega

/-- Evaluate every term of a row once and record the number of pair visits. -/
def row (xs : List α) (f : α → Int) : Int × Nat :=
  match xs with
  | [] => (0,0)
  | x :: xs =>
    let t := row xs f
    (f x + t.1, 1+t.2)

theorem row_spec (xs : List α) (f : α → Int) :
    row xs f = (sum xs f, xs.length) := by
  induction xs <;> simp_all [row, Nat.add_comm]

def unordered (xs : List α) (f : α → α → Int) : Int × Nat :=
  match xs with
  | [] => (0,0)
  | x :: xs =>
    let r := row xs (f x)
    let rest := unordered xs f
    (r.1+rest.1, r.2+rest.2)

theorem unordered_spec (xs : List α) (f : α → α → Int) :
    unordered xs f = (pairs xs f, pairVisits xs) := by
  induction xs <;> simp_all [unordered, pairs, pairVisits, row_spec]

def score (G : Graph n) (b : Vector Nat n) : Nat × Nat :=
  let r := unordered (List.finRange n) (pairError G.edge (fun i => b[i]))
  (r.1.toNat, 3*r.2+n)

theorem score_spec (G : Graph n) (b : Vector Nat n) :
    score G b = (vectorCost G b, 3*pairVisits (List.finRange n)+n) := by
  simp [score, unordered_spec, vectorCost, Graph.cost]

/-- Raw operation labels use at most four primitive graph/label probes per
vertex. Each first-in-block comparison reads two labels and stops at its
actual first match. Two vertex charges account for the vector writes. -/
def step (G : Graph n) (b : Vector Nat n) (a : Fin n × Op) : Vector Nat n × Nat :=
  let vs := List.finRange n
  let raw := Vector.ofFn (move G.edge (fun i => b[i]) a.2 a.1)
  let rep := Vector.ofFn (fun i : Fin n => find (fun u : Fin n => raw[u] == raw[i]) vs)
  (Vector.ofFn (fun i => ((rep[i]).1.getD i).val),
   6*n + 2*(sumN vs (fun i => (rep[i]).2)))

private theorem vector_fin_get (f : Fin n → α) (i : Fin n) : (Vector.ofFn f)[i] = f i :=
  Vector.getElem_ofFn i.isLt

theorem step_spec (G : Graph n) (b : Vector Nat n) (a : Fin n × Op) :
    (step G b a).1 = update G b a ∧ (step G b a).2 ≤ 6*n + 2*(n*n) := by
  let raw := Vector.ofFn (move G.edge (fun i => b[i]) a.2 a.1)
  have hh (i : Fin n) := find_spec (List.finRange n) (fun u => raw[u] == raw[i])
  constructor
  · apply Vector.ext
    intro i hi
    simp only [step, update, Vector.getElem_ofFn, vector_fin_get, firstInBlock]
    have he := (hh ⟨i,hi⟩).1
    simp only [raw, vector_fin_get] at he
    rw [he]
  · simp only [step, vector_fin_get]
    have h := sumN_le (List.finRange n)
      (fun i : Fin n => (find (fun u => raw[u] == raw[i]) (List.finRange n)).2) n
      (fun i => by simpa using (hh i).2)
    simp only [List.length_finRange] at h
    simp only [raw, vector_fin_get] at h
    omega

def unit (n : Nat) := 6*n^2+8*n+4

theorem candidate_bound (G : Graph n) (b : Vector Nat n) (a : Fin n × Op) :
    (step G b a).2 + (score G (step G b a).1).2 + 1 ≤ unit n := by
  have hs := (step_spec G b a).2
  have hp := pairVisits_formula (List.finRange n)
  simp only [List.length_finRange] at hp
  rw [score_spec]
  dsimp [unit]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at *
  omega

theorem current_bound (G : Graph n) (b : Vector Nat n) : (score G b).2 + 1 ≤ unit n := by
  have hp := pairVisits_formula (List.finRange n)
  simp only [List.length_finRange] at hp
  rw [score_spec]
  dsimp [unit]
  omega

/-- Exactly the first improving candidate is accepted; later candidates
incur no probe charge. -/
def scan (G : Graph n) (b : Vector Nat n) (c : Nat) :
    List (Fin n × Op) → Search.ScanResult (Vector Nat n) × Nat
  | [] => (⟨none,0⟩, 0)
  | a :: tail =>
    let moved := step G b a
    let val := score G moved.1
    let probes := moved.2 + val.2 + 1
    if val.1 < c then (⟨some moved.1,1⟩, probes)
    else
      let rest := scan G b c tail
      (⟨rest.1.found,rest.1.inspected+1⟩, probes + rest.2)

theorem scan_spec (G : Graph n) (b : Vector Nat n) (c : Nat) (xs : List (Fin n × Op)) :
    (scan G b c xs).1 = Search.scan (vectorCost G) (update G b) c xs ∧
      (scan G b c xs).2 ≤ (scan G b c xs).1.inspected * unit n := by
  induction xs with
  | nil => simp [scan, Search.scan]
  | cons a xs ih =>
    have hs := (step_spec G b a).1
    have hw := candidate_bound G b a
    by_cases h : vectorCost G (update G b a) < c
    · simp only [scan, Search.scan, score_spec, hs, h, ↓reduceIte, Nat.one_mul] at hw ⊢
      exact ⟨True.intro,hw⟩
    · simp only [scan, Search.scan, score_spec, hs, h, ↓reduceIte, Nat.add_mul, Nat.one_mul] at hw ⊢
      obtain ⟨hi,hu⟩ := ih
      constructor
      · rw [hi]
      · omega

def descend (G : Graph n) (xs : List (Fin n × Op)) : Nat → Vector Nat n → Search.Result (Vector Nat n) × Nat
  | 0, b => (⟨b,0,0⟩,0)
  | fuel+1, b =>
    let val := score G b
    let trial := scan G b val.1 xs
    let work := val.2+1+trial.2
    match trial.1.found with
    | none => (⟨b,0,trial.1.inspected⟩,work)
    | some q =>
      let next := descend G xs fuel q
      (⟨next.1.state,next.1.updates+1,trial.1.inspected+next.1.inspected⟩,work+next.2)

theorem descend_spec (G : Graph n) (xs : List (Fin n × Op)) (fuel : Nat) (b : Vector Nat n) :
    (descend G xs fuel b).1 = Search.descend xs (vectorCost G) (update G) fuel b ∧
      (descend G xs fuel b).2 ≤
        ((descend G xs fuel b).1.inspected + (descend G xs fuel b).1.updates + 1)*unit n := by
  induction fuel generalizing b with
  | zero => simp [descend, Search.descend]
  | succ fuel ih =>
    have he : (score G b).1 = vectorCost G b := congrArg Prod.fst (score_spec G b)
    have hs := (scan_spec G b (vectorCost G b) xs).1
    have hw := (scan_spec G b (vectorCost G b) xs).2
    have hc := current_bound G b
    simp only [descend, Search.descend, he, hs]
    rw [hs] at hw
    cases hh : (Search.scan (vectorCost G) (update G b) (vectorCost G b) xs).found with
    | none =>
      simp only [Nat.add_zero, Nat.succ_mul]
      exact ⟨True.intro, by omega⟩
    | some q =>
      have hq := ih q
      constructor
      · simp only [hq.1]
      · simp only [Nat.add_mul, Nat.one_mul] at *
        omega

/-- Measured execution including construction of the candidate and singleton
tables and the initial scan to count graph edges. -/
def solve (G : Graph n) : Search.Result (Vector Nat n) × Nat :=
  let r := unordered (List.finRange n) (fun x y => if G.edge x y then 1 else 0)
  let out := descend G (candidates n) r.1.toNat (singletonLabels n)
  (out.1, out.2 + r.2 + 5*n)

theorem solve_refines (G : Graph n) : (solve G).1 = G.solve := by
  simp only [solve, unordered_spec, Graph.solve, Graph.edges]
  exact (descend_spec _ _ _ _).1

theorem solve_probes (G : Graph n) (hn : 0 < n) : (solve G).2 ≤ 198*n^5 := by
  have hr := descend_spec G (candidates n) G.edges (singletonLabels n)
  have hp := pairVisits_formula (List.finRange n)
  simp only [List.length_finRange] at hp
  have hsetup : pairVisits (List.finRange n)+5*n ≤ unit n := by unfold unit; omega
  have hu := hr.2
  rw [hr.1] at hu
  change _ ≤ (G.solve.inspected+G.solve.updates+1)*unit n at hu
  have hfinal := G.solve_workBudget hn
  suffices h : (solve G).2 ≤ workBudget n G.solve.inspected G.solve.updates from Nat.le_trans h hfinal
  simp only [solve, unordered_spec]
  change (descend G _ G.edges _).2 + _ + _ ≤ _
  change _ ≤ (G.solve.inspected+G.solve.updates+2)*unit n
  have hm : (G.solve.inspected+G.solve.updates+2)*unit n = (G.solve.inspected+G.solve.updates+1)*unit n + unit n := Nat.succ_mul _ _
  rw [hm]
  omega

end Clustered.Probes
