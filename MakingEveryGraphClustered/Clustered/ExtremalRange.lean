import Clustered.Runtime

/-! The empty and complete target graphs give the range of editing densities
used in the final section of the manuscript. -/
namespace Clustered

theorem Graph.complementary_costs (G : Graph n) :
    2*((G.cost Fin.val : Int) + (G.cost (fun _ => 0) : Int)) = (n:Int)^2-n := by
  let X := List.finRange n
  have hc (x y : Fin n) : pairError G.edge Fin.val x y + pairError G.edge (fun _ => (0:Nat)) x y =
      1 - (if x = y then (1:Int) else 0) := by
    by_cases h : x = y
    · subst y; simp
    · have hf : x.val ≠ y.val := fun he => h (Fin.ext he)
      cases he : G.edge x y <;> simp [pairError,h,hf,he]
  have hrow (x : Fin n) : sum X (fun y => if x = y then (1:Int) else 0) = 1 := by
    simpa only [X,mem_vertices,if_true] using sum_filter_eq X (vertices_nodup n) x (fun _ => 1)
  have he : sum₂ X (fun x y => pairError G.edge Fin.val x y + pairError G.edge (fun _ => (0:Nat)) x y) =
      sum₂ X (fun x y => 1 - (if x = y then (1:Int) else 0)) :=
    sum_congr X (fun x _ => sum_congr X (fun y _ => hc x y))
  simp only [sum₂,sum_add,sum_sub,sum_const,hrow] at he
  simp only [X,G.ordered_cost,List.length_finRange] at he
  grind only

theorem Graph.edit_range (G : Graph n) : 4*G.tau ≤ n*(n-1) := by
  have h := G.complementary_costs
  have ha := G.tau_le Fin.val
  have hb := G.tau_le (fun _ => 0)
  have hi : 4*(G.tau:Int) ≤ (n:Int)^2 - n := by omega
  cases n with
  | zero => simp at hi ⊢; omega
  | succ n =>
    simp only [Nat.succ_sub_one]
    apply Int.ofNat_le.mp
    change ((4*G.tau : Nat) : Int) ≤ (((n+1)*n : Nat) : Int)
    simp only [Int.natCast_mul,Int.natCast_succ] at *
    have he : ((n:Int)+1)^2-((n:Int)+1) = ((n:Int)+1)*n := by grind
    rw [he] at hi
    exact hi

end Clustered
