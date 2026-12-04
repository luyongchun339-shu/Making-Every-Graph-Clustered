import Clustered.QuarterBase

namespace Clustered.Quarter
open Cut

def applyKernel (X : List α) (K : α → α → Int) (f : α → Int) (x : α) : Int :=
  sum X (fun y => K x y * f y)

private theorem twice_apply (X : List α) (K : α → α → Int)
    (hs : ∀ x y, K x y = K y x) (f : α → Int) :
    sum X (fun v => f v * form X K (K v) f) =
      sum X (fun x => applyKernel X K f x * applyKernel X K f x) := by
  calc
    _ = sum X (fun v => sum X (fun x => (K x v*f v)*applyKernel X K f x)) := by
      apply sum_congr
      intro v _
      unfold form sum₂
      rw [← sum_mul_left]
      apply sum_congr
      intro x _
      unfold applyKernel
      rw [← sum_mul_left, ← sum_mul_left]
      apply sum_congr
      intro y _
      dsimp only
      rw [hs v x]
      grind
    _ = _ := by
      rw [sum_swap X X]
      simp only [sum_mul_right, applyKernel]

private theorem cut_square (X : List α) (K : α → α → Int) (s t : α → Bool) :
    rect X K s t * rect X K s t ≤ (X.length:Int) *
      sum X (fun x => applyKernel X K (fun y => bit (t y)) x * applyKernel X K (fun y => bit (t y)) x) := by
  let r := applyKernel X K (fun y => bit (t y))
  have h : rect X K s t = sum X (fun x => if s x then r x else 0) := by
    apply sum_congr
    intro x _
    cases h : s x
    · simp [h]
    · simp only [h, Bool.true_and, if_true]
      apply sum_congr
      intro y _
      cases hh : t y <;> simp [hh]
  have hsq := sum_cauchy X (fun x => if s x then r x else 0)
  have hmo : sum X (fun x => (if s x then r x else 0) * (if s x then r x else 0)) ≤
      sum X (fun x => r x*r x) := by
    apply sum_mono
    intro x _
    cases h : s x <;> simp
    by_cases hz : 0 ≤ r x
    · exact Int.mul_nonneg hz hz
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  rw [h]
  exact Int.le_trans hsq (Int.mul_le_mul_of_nonneg_left hmo (by omega))

/-- A finite perturbation bound for every cut of a signed symmetric graph.
The trace represents the signed triangle count. This estimate uses a single
test function for each vertex and needs no diagonalization. -/
theorem cut_from_trace (X : List α) (K : α → α → Int)
    (hs : ∀ x y, K x y = K y x) (hw : ∀ x y, K x y = 1 ∨ K x y = -1)
    (E m : Int) (hL : Lower X K E) (hm : 0 ≤ m) (s t : α → Bool) :
    (2*m)*(rect X K s t * rect X K s t) ≤
       (X.length:Int)*(m*m*traceCube X K + (X.length:Int)^3 + (X.length:Int)*((m+1)*(m+1)*E)) := by
  let N := (X.length:Int)
  let f (x : α) := bit (t x)
  let norm := sum X (fun x => applyKernel X K f x * applyKernel X K f x)
  have hn : 0 ≤ N := by dsimp [N]; omega
  have hu : form X K f f ≤ N*N := by
    have h := (sum₂_bounds X (fun x y => f x*K x y*f y) 1 (fun x y => by
      rcases hw x y with h | h <;> cases hx : t x <;> cases hy : t y <;> simp [f,h,hx,hy])).2
    simpa [form, N] using h
  have hp (v : α) :
      -((m+1)*(m+1)*E) ≤ m*m*form X K (K v) (K v) -
        (2*m)*(f v*form X K (K v) f) + N*N := by
    have hv := hL (m+1) (by omega) (fun x => m*K v x - f v*f x)
      (fun x => by rcases hw v x with h | h <;> cases hw : t v <;> cases hx : t x <;>
                   simp [f,h,hw,hx] <;> omega)
    rw [form_perturb X K hs (K v) f m (f v)] at hv
    have hr : f v*f v*form X K f f ≤ N*N := by
      cases h : t v <;> simp [f,h]
      · exact Int.mul_nonneg hn hn
      · exact hu
    have he : 2*m*f v*form X K (K v) f = (2*m)*(f v*form X K (K v) f) := by grind
    rw [he] at hv
    omega
  have hh := sum_mono X (f := fun _ => -((m+1)*(m+1)*E))
    (g := fun v => m*m*form X K (K v) (K v) - (2*m)*(f v*form X K (K v) f) + N*N)
    (fun v _ => hp v)
  rw [sum_const, sum_add, sum_sub, sum_mul_left, sum_mul_left, sum_const, twice_apply X K hs f] at hh
  change N*(-((m+1)*(m+1)*E)) ≤ m*m*traceCube X K - (2*m)*norm + N*(N*N) at hh
  have hh' : (2*m)*norm ≤ m*m*traceCube X K + N^3 + N*((m+1)*(m+1)*E) := by
    rw [Int.mul_neg] at hh
    have he : N*(N*N) = N^3 := by grind
    rw [he] at hh
    omega
  have hc := cut_square X K s t
  change rect X K s t * rect X K s t ≤ N*norm at hc
  calc
    _ ≤ (2*m)*(N*norm) := Int.mul_le_mul_of_nonneg_left hc (by omega)
    _ = N*((2*m)*norm) := by grind
    _ ≤ _ := Int.mul_le_mul_of_nonneg_left hh' hn

end Clustered.Quarter
