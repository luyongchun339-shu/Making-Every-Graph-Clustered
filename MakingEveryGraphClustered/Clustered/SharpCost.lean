import Clustered.Sharpness
import Clustered.Counting

namespace Clustered.Sharp

/-- Remove repeated block names so each nonempty block contributes once. -/
private def distinctLabels : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ distinctLabels xs then distinctLabels xs else x :: distinctLabels xs

private theorem labels_mem (xs : List Nat) (a : Nat) : a ∈ distinctLabels xs ↔ a ∈ xs := by
  induction xs generalizing a with
  | nil => simp [distinctLabels]
  | cons x xs ih =>
    simp only [distinctLabels]
    split <;> simp_all

private theorem labels_nodup (xs : List Nat) : (distinctLabels xs).Nodup := by
  induction xs with
  | nil => simp [distinctLabels]
  | cons x xs ih => simp only [distinctLabels]; split <;> simp_all

/-- Sum the spectral estimate over the indicators of all editing blocks. -/
private theorem internal_lower {k : Nat} (block : Word k → Nat) :
    -((2:Int)^k * (4:Int)^k) ≤
      sum₂ (vertices k) (fun x y => if block x = block y then H x y else 0) := by
  let X := vertices k
  let r := (2:Int)^k
  let n := (4:Int)^k
  let L := distinctLabels (X.map block)
  let f (b : Nat) (x : Word k) : Int := if block x = b then 1 else 0
  have hL : L.Nodup := labels_nodup _
  have hm (x : Word k) : block x ∈ L := (labels_mem _ _).mpr (List.mem_map.mpr ⟨x, complete x, rfl⟩)
  have hv (x : Word k) : sum L (fun b => f b x * f b x) = 1 := by
    calc
      _ = sum L (fun b => if block x = b then 1 else 0) := by
        apply sum_congr
        intro b _
        simp only [f]
        split <;> decide
      _ = _ := by simpa [hm x] using sum_filter_eq L hL (block x) (fun _ => (1:Int))
  have hp (x y : Word k) : sum L (fun b => f b x * H x y * f b y) =
      if block x = block y then H x y else 0 := by
    calc
      _ = sum L (fun b => if block x = b then H x y * f b y else 0) := by
        apply sum_congr
        intro b _
        by_cases hb : block x = b <;> simp [f, hb]
      _ = _ := by
        rw [sum_filter_eq L hL (block x) (fun b => H x y * f b y)]
        by_cases hb : block x = block y <;> simp [hm x, hm y, f, hb, eq_comm (a := block y) (b := block x)]
  have hinner : sum L (fun b => sum X (fun x => sum X (fun y => f b x * H x y * f b y))) =
      sum₂ X (fun x y => if block x = block y then H x y else 0) := by
    rw [sum_swap L X]
    apply sum_congr
    intro x _
    rw [sum_swap L X]
    apply sum_congr
    intro y _
    exact hp x y
  have hn : sum L (fun b => sum X (fun x => f b x * f b x)) = n := by
    rw [sum_swap L X]
    simp [hv, sum_const, X, n, length_vertices]
  have hs := sum_nonneg L (f := fun b =>
      sum X (fun x => sum X (fun y => f b x * H x y * f b y)) + r * sum X (fun x => f b x * f b x))
      (fun b _ => by
        have hh := spectral_lower (f b)
        change - (r * sum X (fun x => f b x * f b x)) ≤ sum X (fun x => sum X (fun y => f b x * H x y * f b y)) at hh
        change 0 ≤ sum X (fun x => sum X (fun y => f b x * H x y * f b y)) + r * sum X (fun x => f b x * f b x)
        omega)
  rw [sum_add, sum_mul_left, hn, hinner] at hs
  change -(r*n) ≤ sum₂ X _
  omega

/-- Lower bound uniform over every vertex partition. The count in the statement
uses ordered pairs; its left side is four times the unordered editing cost. -/
theorem edit_lower {k : Nat} (block : Word k → Nat) :
    (4:Int)^k * (4:Int)^k - 3*(4:Int)^k - 2*((2:Int)^k * (4:Int)^k) ≤
      2 * sum₂ (vertices k) (pairError edge block) := by
  let X := vertices k
  let n := (4:Int)^k
  let r := (2:Int)^k
  have cl : (X.length : Int) = n := by simp [X, n, length_vertices]
  have hdiag (x : Word k) : sum X (fun y => if x = y then (2:Int) else 0) = 2 := by
    simpa [X, complete] using sum_filter_eq X (nodup k) x (fun _ => (2:Int))
  have he : 2 * sum₂ X (pairError edge block) =
      n*n - n + 2*sum₂ X (fun x y => if block x = block y then H x y else 0) - n*2 := by
    calc
      _ = sum₂ X (fun x y => 1 - H x y + 2*(if block x = block y then H x y else 0) -
            (if x = y then 2 else 0)) := by
        unfold sum₂
        rw [← sum_mul_left]
        apply sum_congr
        intro x _
        rw [← sum_mul_left]
        apply sum_congr
        intro y _
        by_cases hxy : x = y
        · subst y; simp
        · rcases Hsign x y with h | h <;> by_cases hb : block x = block y <;>
            simp [pairError, edge, hxy, hb, h]
      _ = _ := by
        have ht : sum X (fun x => sum X (H x)) = n := totalMatrix k
        simp only [sum₂, sum_sub, sum_add, sum_const, cl, Int.mul_one, sum_mul_left,
          ht, hdiag]
  have hs := internal_lower block
  change -(r*n) ≤ sum₂ X _ at hs
  change n*n - 3*n - 2*(r*n) ≤ 2*sum₂ X _
  rw [he]
  omega

end Clustered.Sharp
