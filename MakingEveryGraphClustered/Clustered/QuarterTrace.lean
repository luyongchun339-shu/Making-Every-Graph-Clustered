import Clustered.QuarterBase

namespace Clustered.Quarter
open Cut

private theorem sum₃_plus (X : List α) (f g : α → α → α → Int) :
    sum₃ X (fun x y z => f x y z + g x y z) = sum₃ X f + sum₃ X g := by
  simp only [sum₃, sum₂, sum_add]

private theorem sum₃_minus (X : List α) (f g : α → α → α → Int) :
    sum₃ X (fun x y z => f x y z - g x y z) = sum₃ X f - sum₃ X g := by
  simp only [sum₃, sum₂, sum_sub]

/-- Express the signed triangle trace in terms of unordered P₃, the signed
edge total, and signed degrees. Repeated endpoints are included explicitly. -/
theorem signed_trace (G : Graph n) :
    traceCube (List.finRange n) (signed G) =
      16*(G.paths:Int) - (n:Int)^3 + 8*sum₂ (List.finRange n) (fun x y => bit (G.edge x y)) +
      (n:Int)*sum₂ (List.finRange n) (signed G) +
      sum (List.finRange n) (fun v => sum (List.finRange n) (signed G v) ^ 2) := by
  let X := List.finRange n
  let K := signed G
  let N := (n:Int)
  have hN : (X.length:Int) = N := by simp [X,N]
  let p (x y _ : Fin n) := K x y
  let w (x y z : Fin n) := K x y*K x z
  let tri (x y z : Fin n) := K x y*K y z*K x z
  have hT : sum₃ X tri = traceCube X K := rfl
  have hP : sum₃ X p = N*sum₂ X K := by
    simp only [p, sum₃, sum₂, sum_const, hN, sum_mul_left]
  have hW : sum₃ X w = sum X (fun v => sum X (K v)^2) := by
    simpa only [w, Int.pow_succ, Int.pow_zero, Int.one_mul] using sum₃_wedges X K
  have hc : sum₃ X (fun _ _ _ => (1:Int)) = N^3 := by
    simp only [sum₃, sum₂, sum_const, hN, Int.mul_one]
    grind
  have h := pathSum_graph G
  have hExp : pathSum X (graphLayers G) =
      sum₃ X (fun x y z => (1:Int) - p x y z - p z x y + p y z x + w x y z -
          w y z x - w z x y + tri x y z) := by
    apply sum₃_congr
    intro x _ y _ z _
    simp only [graph_val, Layers.compl_val, p,w,tri,K,signed, G.symm z x, G.symm y x, G.symm z y]
    grind
  have hp₁ := sum₃_rotate X p
  have hp₂ := sum₃_rotate X (fun x y z => p y z x)
  have hw₁ := sum₃_rotate X w
  have hw₂ := sum₃_rotate X (fun x y z => w y z x)
  rw [hExp] at h
  simp only [sum₃_plus, sum₃_minus, hp₂, hp₁, hw₂, hw₁, hP, hW, hc, hT] at h
  change traceCube X K = 16*(G.paths:Int) - N^3 + 8*sum₂ X (fun x y => bit (G.edge x y)) +
      N*sum₂ X K + sum X (fun v => sum X (K v)^2)
  dsimp only [X,N,K] at *
  omega

end Clustered.Quarter
