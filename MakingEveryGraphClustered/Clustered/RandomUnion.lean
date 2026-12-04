import Clustered.RandomTail

namespace Clustered.RandomGraph
open Cut

def flag (P : Prop) [Decidable P] : Int := if P then 1 else 0

theorem flag_nonneg (P : Prop) [Decidable P] : 0 ≤ flag P := by unfold flag; split <;> decide

theorem fixed_tail (n q S : Nat) (b : Partition n)
    (hM : (edges n).length = 2*(q+1)*(2*(q+1)*S)) :
    (2:Int)^S * sum (space n) (fun f => flag ((graph f).cost b ≤ q*(2*(q+1)*S))) ≤
      ((space n).length:Int) := by
  let D := 2*(q+1)
  let d := (D:Int)
  let M := (edges n).length
  let C := q*(D*S)
  have hd : 1 ≤ d := by dsimp [d,D]; omega
  have hm : M = D*(D*S) := hM
  let F := fun f : Key n → Bool => flag ((graph f).cost b ≤ C)
  have h (f : Key n → Bool) : (2^S*d^M)*F f ≤
      (d+1)^(M-(graph f).cost b)*(d-1)^((graph f).cost b) := by
    by_cases hc : (graph f).cost b ≤ C
    · simp only [F,flag,hc,↓reduceIte,Int.mul_one]
      rw [hm]; exact weight_bad q S _ hc
    · simp only [F,flag,hc,↓reduceIte,Int.mul_zero]
      exact Int.mul_nonneg (Int.pow_nonneg (by omega)) (Int.pow_nonneg (by omega))
  have hh := sum_mono (space n) (fun f _ => h f)
  rw [sum_mul_left,cost_generating_function] at hh
  have hp : 0 < d^M := Int.pow_pos (by omega)
  have hpow : ((d+1)+(d-1))^M = 2^M*d^M := by rw [←pow_product]; congr 1; omega
  change _ ≤ ((d+1)+(d-1))^M at hh
  rw [hpow] at hh
  have hlen : ((space n).length:Int) = 2^M := by simp [space,M,samples_length]
  rw [hlen]
  change 2^S*sum (space n) F ≤ _
  apply Int.le_of_mul_le_mul_right (a := d^M)
  · grind only
  · exact hp

private def assignments [DecidableEq α] (vals : List β) (base : β) : List α → List (α → β)
  | [] => [fun _ => base]
  | x :: tail => vals.flatMap (fun v => (assignments vals base tail).map
      (fun f u => if u = x then v else f u))

private theorem flat_length (xs : List α) (f : α → List β) (c : Nat) (h : ∀ x, (f x).length = c) :
    (xs.flatMap f).length = xs.length*c := by induction xs <;> simp_all [Nat.succ_mul] <;> omega

private theorem assign_len [DecidableEq α] (xs : List α) (vs : List β) (b : β) :
    (assignments vs b xs).length = vs.length^xs.length := by
  induction xs with
  | nil => simp [assignments]
  | cons a xs ih =>
    simp only [assignments,List.length_cons,Nat.pow_succ]
    rw [flat_length _ _ (vs.length^xs.length) (fun _ => by simp [ih]),Nat.mul_comm]

private theorem assign_mem [DecidableEq α] (xs : List α) (vs : List β) (base : β) (b : α → β)
    (hb : ∀ x, b x ∈ vs) :
    ∃ f ∈ assignments vs base xs, ∀ x ∈ xs, f x = b x := by
  induction xs with
  | nil => exact ⟨fun _ => base,by simp [assignments],by simp⟩
  | cons a xs ih =>
    obtain ⟨f,hf,h⟩ := ih
    let g := fun x => if x = a then b a else f x
    refine ⟨g,List.mem_flatMap.mpr ⟨b a,hb a,List.mem_map.mpr ⟨f,hf,rfl⟩⟩,?_⟩
    intro x hx
    by_cases he : x = a
    · simp [g,he]
    · simp [g,he,h _ ((List.mem_cons.mp hx).resolve_left he)]

def partitions (n : Nat) : List (Partition n) := assignments (List.range n) 0 (List.finRange n)

theorem partitions_length (n : Nat) : (partitions n).length = n^n := by simp [partitions,assign_len]

theorem minimizer_in_list (G : Graph n) : ∃ b ∈ partitions n, G.cost b = G.tau := by
  let raw := Vector.ofFn G.optimum
  let b := fun x => (firstInBlock raw x).val
  obtain ⟨f,hf,h⟩ := assign_mem (List.finRange n) (List.range n) 0 b
    (fun x => List.mem_range.mpr (firstInBlock raw x).isLt)
  have heq x y : f x = f y ↔ G.optimum x = G.optimum y := by
    rw [h x (mem_vertices x),h y (mem_vertices y)]
    have h := firstInBlock_eq raw x y
    change (firstInBlock raw x).val = (firstInBlock raw y).val ↔ _
    have hx (i : Fin n) : raw[i] = G.optimum i := Vector.getElem_ofFn i.isLt
    simpa only [Fin.ext_iff,hx] using h
  have hh : pairError G.edge f = pairError G.edge G.optimum := by
    funext x y
    simp only [pairError,heq]
  exact ⟨f,hf,by simp only [Graph.tau,Graph.cost,hh]⟩

/-- Union bound over the n^n labelled partitions. `2^S` can be made
arbitrarily larger than `n^n` at any fixed relative cost threshold. -/
theorem union_tail (n q S : Nat)
    (hM : (edges n).length = 2*(q+1)*(2*(q+1)*S)) :
    (2:Int)^S * sum (space n) (fun f => flag ((graph f).tau ≤ q*(2*(q+1)*S))) ≤
      (n:Int)^n * ((space n).length:Int) := by
  let C := q*(2*(q+1)*S)
  have hpoint (f : Key n → Bool) : flag ((graph f).tau ≤ C) ≤
      sum (partitions n) (fun b => flag ((graph f).cost b ≤ C)) := by
    by_cases hh : (graph f).tau ≤ C
    · obtain ⟨b,hb,he⟩ := minimizer_in_list (graph f)
      have h := le_sum_of_mem (partitions n) (f := fun b => flag ((graph f).cost b ≤ C))
        (fun _ _ => flag_nonneg _) hb
      change flag ((graph f).cost b ≤ C) ≤ _ at h
      rw [he] at h
      exact h
    · simp only [flag,hh,↓reduceIte]
      exact sum_nonneg _ (fun _ _ => flag_nonneg _)
  have hu := sum_mono (space n) (fun f _ => hpoint f)
  rw [sum_swap] at hu
  have hh := Int.mul_le_mul_of_nonneg_left hu (Int.pow_nonneg (n := (2:Int)) (by decide) (m:=S))
  have hg := sum_mono (partitions n) (fun b _ => fixed_tail n q S b hM)
  rw [sum_const,partitions_length,Int.natCast_pow] at hg
  rw [sum_mul_left] at hg
  exact Int.le_trans hh hg

end Clustered.RandomGraph
