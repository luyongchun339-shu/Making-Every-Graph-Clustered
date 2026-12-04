import Clustered.SharpCost
import Clustered.SharpPaths
import Clustered.SharpArithmetic

/-! Sharpness for true finite graphs. The witnesses are explicit symplectic
graphs, giving a deterministic alternative to the manuscript's probabilistic
proof. Quantifying over positive rational gaps expresses sharpness without
adding a real-analysis dependency. -/
namespace Clustered

def Sharp.graph (k : Nat) : Graph (Sharp.vertices k).length :=
  Graph.ofList (Sharp.vertices k) Sharp.edge Sharp.edge_symm Sharp.edge_self

theorem Sharp.graph_bounds (k : Nat) :
    let G := Sharp.graph k
    let r := (2 : Int)^k
    r^4 ≤ 4*(G.tau : Int) + (2*r+3)*r^2 ∧ 16*(G.paths : Int) ≤ r^6 := by
  let G := Sharp.graph k
  have hcost := Graph.ofList_cost (Sharp.vertices k) (Sharp.nodup k) Sharp.edge
    Sharp.edge_symm Sharp.edge_self G.optimum
  change 2*(G.tau : Int) = _ at hcost
  have hlo := Sharp.edit_lower (liftLabels (Sharp.vertices k) G.optimum)
  rw [← hcost, ← Sharp.square_order] at hlo
  have hp := Graph.ofList_paths (Sharp.vertices k) (Sharp.nodup k) Sharp.edge
    Sharp.edge_symm Sharp.edge_self
  change 6*(G.paths : Int) = _ at hp
  have hc := ordered_paths_le_centers (Sharp.vertices k) Sharp.edge Sharp.edge_symm
  rw [← hp] at hc
  have hu := Sharp.centered_upper k
  rw [← Sharp.square_order] at hu
  change (2^k : Int)^4 ≤ 4*(G.tau : Int) + (2*2^k+3)*(2^k)^2 ∧
    16*(G.paths : Int) ≤ (2^k)^6
  constructor <;> grind only

/-- For every rational factor `a / b < 1` with nonnegative numerator,
a finite simple graph violates the proposed stronger inequality. -/
theorem best_constant (a b : Nat) (hab : a < b) :
    ∃ (n : Nat) (G : Graph n), a * (n * G.paths) < b * G.tau^2 := by
  let k := 12*(b+1)
  let G := Sharp.graph k
  refine ⟨(Sharp.vertices k).length, G, ?_⟩
  obtain ⟨ht, hp⟩ := Sharp.graph_bounds k
  have hpow := two_power_large k
  have hr : 12*((b:Int)+1) ≤ (2:Int)^k := by
    have hh : 12*(b+1) ≤ (2:Nat)^k := by change k ≤ 2^k; omega
    have hi : ((12*(b+1) : Nat) : Int) ≤ (((2:Nat)^k : Nat) : Int) := by omega
    simpa only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow, show (((12:Nat):Int)) = 12 by decide, show (((2:Nat):Int)) = 2 by decide, Int.natCast_one] using hi
  have ha : 0 ≤ (a:Int) := Int.natCast_nonneg _
  have hh := sharp_ratio_arithmetic a b ((2:Int)^k) G.tau G.paths ha (by omega) hr ht hp
  have hn : ((Sharp.vertices k).length : Int) = ((2:Int)^k)^2 := by
    rw [Sharp.length_vertices, Int.natCast_pow]
    have := Sharp.square_order k
    grind
  have castGoal : ((a * ((Sharp.vertices k).length * G.paths) : Nat) : Int) <
      ((b * G.tau^2 : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.natCast_pow, hn]
    exact hh
  omega

end Clustered
