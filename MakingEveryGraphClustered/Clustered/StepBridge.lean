import Clustered.CutPaths
import Clustered.Algorithm

/-! Rational fractional assignments on a graph step kernel. The d slots at
each vertex record rational probabilities with denominator d. A vacant slot
is unassigned and agrees with no other slot. Normalized editing cost is
stepEdit/(2 n² d²). -/
namespace Clustered.StepBridge
open Cut

def same : Option Nat → Option Nat → Bool
  | some a, some b => a == b
  | _, _ => false

def loss (a : Bool) (p q : Option Nat) : Int := if a = same p q then 0 else 1

def off (G : Graph n) (p : Fin n → Fin d → Option Nat) (x y : Fin n) (i j : Fin d) : Int :=
  if x = y then 0 else loss (G.edge x y) (p x i) (p y j)

def offEdit (G : Graph n) (p : Fin n → Fin d → Option Nat) : Int :=
  sum₂ (List.finRange n) (fun x y => sum₂ (List.finRange d) (off G p x y))

def stepEdit (G : Graph n) (p : Fin n → Fin d → Option Nat) : Int :=
  sum₂ (List.finRange n) (fun x y => sum₂ (List.finRange d) (fun i j =>
    loss (G.edge x y) (p x i) (p y j)))

private theorem off_le (G : Graph n) (p : Fin n → Fin d → Option Nat) : offEdit G p ≤ stepEdit G p := by
  apply sum_mono
  intro x _
  apply sum_mono
  intro y _
  apply sum_mono
  intro i _
  apply sum_mono
  intro j _
  change off G p x y i j ≤ loss _ _ _
  by_cases h : x = y <;> simp [off,h,loss] <;> split <;> decide

private def freeze (p : Fin n → Fin d → Option Nat) (u : Fin n) (t : Fin d) (x : Fin n) (i : Fin d) :=
  if x = u then p u t else p x i

private theorem freeze_sum (G : Graph n) (p : Fin n → Fin d → Option Nat) (u : Fin n) :
    sum (List.finRange d) (fun t => offEdit G (freeze p u t)) = (d:Int)*offEdit G p := by
  let V := List.finRange n
  let I := List.finRange d
  have hp (x y : Fin n) : sum I (fun t => sum₂ I (off G (freeze p u t) x y)) =
      (d:Int)*sum₂ I (off G p x y) := by
    change sum I (fun t => sum I (fun i => sum I (fun j => off G (freeze p u t) x y i j))) = (d:Int)*sum I (fun i => sum I (fun j => off G p x y i j))
    by_cases he : x = y
    · subst y; simp [off]
    by_cases hx : x = u
    · subst x
      have hy : y ≠ u := Ne.symm he
      simp only [off,he,↓reduceIte,freeze,hy,sum_const,sum_mul_left,I,List.length_finRange]
    · by_cases hy : y = u
      · subst y
        simp only [off,he,↓reduceIte,freeze,sum_const,sum_mul_left,I,List.length_finRange]
        rw [sum_swap]
      · simp only [off,he,↓reduceIte,freeze,hx,hy,sum_const,I,List.length_finRange]
  change sum I (fun t => sum V (fun x => sum V (fun y => sum₂ I (off G (freeze p u t) x y)))) = _
  rw [sum_swap]
  change _ = (d:Int)*sum V (fun x => sum V (fun y => sum₂ I (off G p x y)))
  rw [← sum_mul_left]
  apply sum_congr
  intro x _
  rw [sum_swap, ← sum_mul_left]
  exact sum_congr V (fun y _ => hp x y)

private theorem freeze_le (G : Graph n) (p : Fin n → Fin d → Option Nat) (hd : 0 < d) (u : Fin n) :
    ∃ t, offEdit G (freeze p u t) ≤ offEdit G p := by
  apply Classical.byContradiction
  intro hn
  have hh (t : Fin d) : offEdit G p + 1 ≤ offEdit G (freeze p u t) := by
    have h : ¬ offEdit G (freeze p u t) ≤ offEdit G p := fun he => hn ⟨_,he⟩
    omega
  have h := sum_mono (List.finRange d) (fun t _ => hh t)
  rw [sum_const,List.length_finRange,freeze_sum,Int.mul_add,Int.mul_one] at h
  omega

private theorem round (G : Graph n) (hd : 0 < d) (todo : List (Fin n))
    (p : Fin n → Fin d → Option Nat) :
    ∃ q, offEdit G q ≤ offEdit G p ∧
      (∀ x ∈ todo, ∀ i j, q x i = q x j) ∧ (∀ x, x ∉ todo → ∀ i, q x i = p x i) := by
  induction todo generalizing p with
  | nil => exact ⟨p, Int.le_refl _, by simp, by simp⟩
  | cons u todo ih =>
    obtain ⟨t, ht⟩ := freeze_le G p hd u
    obtain ⟨q,hq,hh,ho⟩ := ih (freeze p u t)
    refine ⟨q,Int.le_trans hq ht,?_,?_⟩
    · intro x hx i j
      by_cases h : x ∈ todo
      · exact hh x h i j
      · have he : x = u := (List.mem_cons.mp hx).resolve_right h
        subst x
        simp [ho u h, freeze]
    · intro x hx i
      have h : x ∉ todo := fun hm => hx (by simp [hm])
      have h' : x ≠ u := fun he => hx (by simp [he])
      simp [ho x h,freeze,h']

private def label (x : Fin n) : Option Nat → Nat
  | some a => 2*a
  | none => 2*x.val+1

private theorem hard_off (G : Graph n) (p : Fin n → Option Nat) :
    offEdit G (d := d) (fun x _ => p x) = (d:Int)*d*(2*(G.cost (fun x => label x (p x)):Int)) := by
  have h (x y : Fin n) (i j : Fin d) : off G (fun x _ => p x) x y i j =
      pairError G.edge (fun x => label x (p x)) x y := by
    by_cases he : x = y
    · subst y; simp [off]
    have hv : x.val ≠ y.val := fun eq => he (Fin.ext eq)
    cases hx : p x <;> cases hy : p y <;>
      simp [off,he,loss,label,same,pairError,hx,hy] <;> grind
  let V := List.finRange n
  let I := List.finRange d
  change sum V (fun x => sum V (fun y => sum I (fun i => sum I (fun j => off G (fun x _ => p x) x y i j)))) = _
  simp only [h,sum_const,I,V,List.length_finRange,sum_mul_left,Graph.ordered_cost]
  grind

/-- Lower estimate in the graph-to-step-kernel lemma for every rational
fractional partition, including unassigned portions of vertex intervals. -/
theorem lower (G : Graph n) (p : Fin n → Fin d → Option Nat) (hd : 0 < d) :
    (d:Int)*d*(2*(G.tau:Int)) ≤ stepEdit G p := by
  obtain ⟨q, hq, hr, _⟩ := round G hd (List.finRange n) p
  let l := fun x => q x ⟨0,hd⟩
  have he : q = fun x _ => l x := funext (fun x => funext (fun i => hr x (mem_vertices x) i ⟨0,hd⟩))
  rw [he,hard_off] at hq
  have ht := G.tau_le (fun x => label x (l x))
  have hti : 2*(G.tau:Int) ≤ 2*(G.cost (fun x => label x (l x)):Int) := by omega
  have hd' : 0 ≤ (d:Int)*d := Int.mul_nonneg (by omega) (by omega)
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hti hd') (Int.le_trans hq (off_le G p))

/-- The hard optimum realizes exactly the diagonal correction n*d² in
the unnormalized step cost. -/
theorem upper (G : Graph n) (d : Nat) :
    ∃ p : Fin n → Fin d → Option Nat,
      stepEdit G p = (d:Int)*d*(2*(G.tau:Int)+(n:Int)) := by
  refine ⟨fun x _ => some (G.optimum x), ?_⟩
  have h (x y : Fin n) : loss (G.edge x y) (some (G.optimum x)) (some (G.optimum y)) =
      pairError G.edge G.optimum x y + (if x = y then 1 else 0) := by
    by_cases he : x = y
    · subst y; simp [loss,same,G.loopless]
    · by_cases hb : G.optimum x = G.optimum y <;> cases hg : G.edge x y <;>
        simp [he,hb,hg,loss,same,pairError,beq_iff_eq]
  have diag (x : Fin n) : sum (List.finRange n) (fun y => if x = y then (1:Int) else 0) = 1 :=
    (sum_filter_eq (List.finRange n) (vertices_nodup n) x (fun _ => 1)).trans (if_pos (mem_vertices x))
  simp only [stepEdit,sum₂,h,sum_const,List.length_finRange,sum_mul_left,sum_add,diag,Int.mul_one,G.ordered_cost]
  change _ = _*(2*(G.cost G.optimum:Int)+(n:Int))
  grind

theorem path_step (G : Graph n) :
    pathSum (List.finRange n) (graphLayers G) = 16*((G.paths:Int)+(G.edges:Int)) := by
  have h := ordered_two (List.finRange n) (fun x y => bit (G.edge x y))
    (fun x y => congrArg bit (G.symm x y)) (fun x => by simp [G.loopless])
  have he : (G.edges:Int) = pairs (List.finRange n) (fun x y => bit (G.edge x y)) := by
    apply Int.toNat_of_nonneg
    apply pairs_nonneg
    intro x y
    cases G.edge x y <;> decide
  rw [pathSum_graph, he]
  change _ + 8 * (sum _ _) = _
  rw [h]
  grind

end Clustered.StepBridge
