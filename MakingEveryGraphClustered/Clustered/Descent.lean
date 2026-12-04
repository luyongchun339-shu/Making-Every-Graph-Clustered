import Std

/-! First-improvement search on a natural-valued cost. Counts of accepted moves
and inspected candidates are returned together with the final state. -/
namespace Clustered.Search

structure ScanResult (S : Type) where
  found : Option S
  inspected : Nat

def scan (score : S → Nat) (next : A → S) (current : Nat) : List A → ScanResult S
  | [] => ⟨none, 0⟩
  | a :: rest =>
    let q := next a
    if score q < current then ⟨some q, 1⟩ else
      let tail := scan score next current rest
      ⟨tail.found, tail.inspected + 1⟩

theorem scan_le (score : S → Nat) (next : A → S) (c : Nat) (xs : List A) :
    (scan score next c xs).inspected ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    simp only [scan, List.length_cons]
    split <;> simp_all

theorem scan_some (score : S → Nat) (next : A → S) (c : Nat) (xs : List A) (q : S)
    (h : (scan score next c xs).found = some q) : score q < c := by
  induction xs with
  | nil => simp [scan] at h
  | cons a xs ih =>
    simp only [scan] at h
    split at h
    next ha => cases h; exact ha
    next => exact ih h

theorem scan_none (score : S → Nat) (next : A → S) (c : Nat) (xs : List A)
    (h : (scan score next c xs).found = none) : ∀ a ∈ xs, c ≤ score (next a) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [scan] at h
    split at h
    next => cases h
    next ha =>
      intro b hb
      rcases List.mem_cons.mp hb with he | hi
      · subst b; omega
      · exact ih h b hi

structure Result (S : Type) where
  state : S
  updates : Nat
  inspected : Nat

def descend (xs : List A) (score : S → Nat) (step : S → A → S) : Nat → S → Result S
  | 0, s => ⟨s, 0, 0⟩
  | fuel + 1, s =>
    let trial := scan score (step s) (score s) xs
    match trial.found with
    | none => ⟨s, 0, trial.inspected⟩
    | some q =>
      let r := descend xs score step fuel q
      ⟨r.state, r.updates + 1, trial.inspected + r.inspected⟩

theorem descend_spec (xs : List A) (score : S → Nat) (step : S → A → S)
    (fuel : Nat) (s : S) (enough : score s ≤ fuel) :
    let r := descend xs score step fuel s
    (∀ a ∈ xs, score r.state ≤ score (step r.state a)) ∧
    score r.state + r.updates ≤ score s ∧ r.inspected ≤ (r.updates + 1) * xs.length := by
  induction fuel generalizing s with
  | zero =>
    dsimp [descend]
    constructor
    · intro a _; omega
    · simp
  | succ fuel ih =>
    simp only [descend]
    cases eq : (scan score (step s) (score s) xs).found with
    | none =>
      exact ⟨scan_none _ _ _ _ eq, by simp, by simpa using scan_le score (step s) (score s) xs⟩
    | some q =>
      have hd := scan_some _ _ _ _ _ eq
      obtain ⟨hl, hu, hc⟩ := ih q (by omega)
      have hs := scan_le score (step s) (score s) xs
      dsimp only
      refine ⟨hl, by omega, ?_⟩
      rw [Nat.succ_mul]
      omega

end Clustered.Search
