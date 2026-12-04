import Clustered.Sharpness
import Clustered.Reindex

namespace Clustered.Sharp

/-- Eight times the centered-path probability numerator with designated
endpoints x,y, summed over the possible center. Diagonal endpoints are allowed
in this intermediate expression; this only enlarges the count. -/
private theorem centers_at {k : Nat} (x y : Word k) :
    8 * sum (vertices k) (fun v => pathCenter edge v x y) =
      (1 + H x y) * ((4:Int)^k - sum (vertices k) (H x) - sum (vertices k) (H y) +
        (if x = y then (4:Int)^k else 0)) := by
  let X := vertices k
  have cl : ((vertices k).length : Int) = (4:Int)^k := by simp [length_vertices]
  calc
    _ = sum X (fun v => (1 + H x y) * (1 - H x v - H y v + H x v * H y v)) := by
      rw [← sum_mul_left]
      apply sum_congr
      intro v _
      rcases Hsign x y with h | h <;> rcases Hsign x v with p | p <;>
        rcases Hsign y v with q | q <;> simp [pathCenter, edge, Hsymm v x, Hsymm v y, h, p, q]
    _ = _ := by
      simp only [X, sum_mul_left, sum_add, sum_sub, sum_const, cl, Int.mul_one, orthogonal]

/-- The row of centered counts indexed by the first endpoint. -/
private theorem centers_row {k : Nat} (x : Word k) :
    8 * sum (vertices k) (fun y => sum (vertices k) (fun v => pathCenter edge v x y)) ≤
      (4:Int)^k * (4:Int)^k := by
  let X := vertices k
  let n := (4:Int)^k
  have cl : (X.length : Int) = n := by simp [X, n, length_vertices]
  by_cases ho : x = origin k
  · subst x
    simp [pathCenter, edge, Horigin, sum_zero]
    exact Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide))) (Int.le_of_lt (Int.pow_pos (by decide)))
  have hsum (a : Word k) (f : Word k → Int) :
      sum X (fun y => f y * (if a = y then n else 0)) = f a * n := by
    calc
      _ = sum X (fun y => if a = y then f y * n else 0) := by
        apply sum_congr
        intro y _
        split <;> simp_all
      _ = _ := by simp [sum_filter_eq X (nodup k), X, complete]
  have hz : sum X (H x) = 0 := by simp [X, rowSum, ho]
  have hr : sum X (fun y => 1 + H x y) = n := by
    simp [sum_add, sum_const, hz, cl]
  have he : 8 * sum X (fun y => sum X (fun v => pathCenter edge v x y)) =
      sum X (fun y => (1+H x y)*n - (1+H x y)*(if origin k = y then n else 0) +
                       (1+H x y)*(if x = y then n else 0)) := by
    rw [← sum_mul_left]
    apply sum_congr
    intro y _
    rw [centers_at, rowSum, rowSum]
    simp only [ho, if_false, Int.sub_zero, eq_comm (a := y) (b := origin k)]
    grind
  change 8 * sum X _ ≤ n*n
  rw [he, sum_add, sum_sub, sum_mul_right, hr, hsum (origin k) (fun y => 1+H x y),
    hsum x (fun y => 1+H x y)]
  simp

/-- The graph has at most n³/16 induced P₃'s on unordered triples. The
denominator is represented in this ordered centered version by a factor 8. -/
theorem centered_upper (k : Nat) :
    8 * sum₃ (vertices k) (pathCenter edge) ≤ (4:Int)^k * (4:Int)^k * (4:Int)^k := by
  let X := vertices k
  let n := (4:Int)^k
  have cl : (X.length : Int) = n := by simp [X, n, length_vertices]
  have hr := sum₃_rotate X (fun x y v => pathCenter edge v x y)
  change sum₃ X (pathCenter edge) = _ at hr
  rw [hr]
  change 8 * sum X _ ≤ n*n*n
  rw [← sum_mul_left]
  have hn := sum_nonneg X (f := fun x => n*n - 8 * sum X (fun y => sum X (fun v => pathCenter edge v x y)))
    (fun x _ => Int.sub_nonneg_of_le (centers_row x))
  simp only [sum_sub, sum_const, cl] at hn
  have hh : n*(n*n) = n*n*n := by grind
  rw [hh] at hn
  change sum X (fun x => 8 * sum X (fun y => sum X (fun v => pathCenter edge v x y))) ≤ n*n*n
  omega

end Clustered.Sharp
