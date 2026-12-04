import Clustered.Unordered
import Clustered.Local

/-! Finite simple graphs on the labelled vertex set `Fin n`. A partition is
specified by its block labels. All partitions are representable in this way.
The graph invariants use unordered pairs and unordered triples. -/
namespace Clustered

structure Graph (n : Nat) where
  edge : Fin n → Fin n → Bool
  symm : ∀ x y, edge x y = edge y x
  loopless : ∀ x, edge x x = false

abbrev Partition (n : Nat) := Fin n → Nat

def Graph.cost (G : Graph n) (b : Partition n) : Nat :=
  (pairs (List.finRange n) (pairError G.edge b)).toNat

def Graph.paths (G : Graph n) : Nat :=
  (triples (List.finRange n) (p3 G.edge)).toNat

theorem Graph.cost_int (G : Graph n) (b : Partition n) :
    (G.cost b : Int) = pairs (List.finRange n) (pairError G.edge b) :=
  Int.toNat_of_nonneg (pairs_nonneg _ _ (pairError_nonneg G.edge b))

theorem Graph.paths_int (G : Graph n) :
    (G.paths : Int) = triples (List.finRange n) (p3 G.edge) := by
  apply Int.toNat_of_nonneg
  apply triples_nonneg
  intro a b c
  unfold p3
  split <;> first | decide | (split <;> decide)

theorem Graph.ordered_cost (G : Graph n) (b : Partition n) :
    sum (List.finRange n) (fun x => sum (List.finRange n) (pairError G.edge b x)) =
      2 * (G.cost b : Int) := by
  rw [G.cost_int, ordered_two _ _ (pairError_symm _ _ G.symm) (pairError_self _ _)]

theorem Graph.ordered_paths (G : Graph n) :
    sum (List.finRange n) (fun x => sum (List.finRange n)
      (fun y => sum (List.finRange n) (p3 G.edge x y))) = 6 * (G.paths : Int) := by
  rw [G.paths_int, ordered_three _ _ (p3_swap12 _ G.symm) (p3_swap23 _ G.symm) (p3_first_eq _)]

/-- An explicit minimizer exists even though a block may have any natural-number name. -/
theorem exists_minimizer {S : Type} (f : S → Nat) (start : S) : ∃ m, ∀ q, f m ≤ f q := by
  classical
  suffices h : ∀ k, ∀ s : S, f s = k → ∃ m, ∀ q, f m ≤ f q from h _ start rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s hs
    by_cases h : ∃ q, f q < f s
    · obtain ⟨q, hq⟩ := h
      exact ih (f q) (hs ▸ hq) q rfl
    · exact ⟨s, fun q => by have hh : ¬ f q < f s := fun e => h ⟨q,e⟩; omega⟩

noncomputable def Graph.optimum (G : Graph n) : Partition n :=
  Classical.choose (exists_minimizer G.cost Fin.val)

noncomputable def Graph.tau (G : Graph n) : Nat := G.cost G.optimum

theorem Graph.tau_le (G : Graph n) (b : Partition n) : G.tau ≤ G.cost b :=
  Classical.choose_spec (exists_minimizer G.cost Fin.val) b

/-- Being a disjoint union of cliques, expressed on all distinct pairs. -/
def Graph.IsCluster (G : Graph n) : Prop :=
  ∃ b : Partition n, ∀ x y, x ≠ y → G.edge x y = decide (b x = b y)

def Graph.LocalOptimal (G : Graph n) (b : Partition n) : Prop :=
  ∀ (v : Fin n) (op : Op), G.cost b ≤ G.cost (move G.edge b op v)

theorem Graph.optimum_local (G : Graph n) : G.LocalOptimal G.optimum :=
  fun v op => G.tau_le (move G.edge G.optimum op v)

theorem Graph.cost_zero_iff (G : Graph n) (b : Partition n) :
    G.cost b = 0 ↔ ∀ x y, x ≠ y → G.edge x y = decide (b x = b y) := by
  have ho := G.ordered_cost b
  constructor
  · intro hz x y hxy
    have h₁ := le_sum_of_mem (List.finRange n) (f := pairError G.edge b x)
      (fun t _ => pairError_nonneg _ _ _ _) (mem_vertices y)
    have h₂ := le_sum_of_mem (List.finRange n)
      (f := fun t => sum (List.finRange n) (pairError G.edge b t))
      (fun t _ => sum_nonneg _ (fun u _ => pairError_nonneg _ _ _ _)) (mem_vertices x)
    by_cases h : G.edge x y = decide (b x = b y)
    · exact h
    · have h₃ : pairError G.edge b x y = 1 := by simp [pairError, hxy, h]
      try dsimp only at h₂
      omega
  · intro h
    have ha (x y : Fin n) : pairError G.edge b x y = 0 := by
      by_cases he : x = y
      · subst y; simp
      · simp [pairError, he, h x y he]
    simp only [show ∀ x, pairError G.edge b x = fun _ => 0 from fun x => funext (ha x),
      sum_zero] at ho
    omega

theorem Graph.tau_zero_iff (G : Graph n) : G.tau = 0 ↔ G.IsCluster := by
  constructor
  · intro h
    exact ⟨G.optimum, (G.cost_zero_iff _).mp h⟩
  · rintro ⟨b, hb⟩
    have h := G.tau_le b
    have h₀ := (G.cost_zero_iff b).mpr hb
    omega

theorem Graph.IsCluster.paths_zero (G : Graph n) (hc : G.IsCluster) : G.paths = 0 := by
  obtain ⟨b, hb⟩ := hc
  have h (x y z : Fin n) : p3 G.edge x y z = 0 := by
    by_cases he : x = y ∨ y = z ∨ z = x
    · simp [p3, he]
    · have hxy : x ≠ y := fun e => he (Or.inl e)
      have hyz : y ≠ z := fun e => he (Or.inr (Or.inl e))
      have hzx : z ≠ x := fun e => he (Or.inr (Or.inr e))
      simp only [p3, if_neg he, hb x y hxy, hb y z hyz, hb z x hzx]
      by_cases h₁ : b x = b y <;> by_cases h₂ : b y = b z <;> by_cases h₃ : b z = b x <;>
        simp_all
  have ho := G.ordered_paths
  simp only [show ∀ x y, p3 G.edge x y = fun _ => 0 from fun x y => funext (h x y),
    sum_zero] at ho
  omega

end Clustered
