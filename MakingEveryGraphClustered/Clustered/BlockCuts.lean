import Clustered.CutPaths

namespace Clustered.Cut

def restrict (b : α → Fin k) (i : Fin k) (S : α → Bool) (x : α) : Bool :=
  decide (b x = i) && S x

theorem sum₂_exchange (as : List α) (bs : List β) (f : α → α → β → β → Int) :
    sum₂ as (fun x y => sum₂ bs (f x y)) = sum₂ bs (fun i j => sum₂ as (fun x y => f x y i j)) := by
  unfold sum₂
  calc
    _ = sum as (fun x => sum bs (fun i => sum as (fun y => sum bs (f x y i)))) :=
      sum_congr as (fun _ _ => sum_swap ..)
    _ = sum bs (fun i => sum as (fun x => sum as (fun y => sum bs (f x y i)))) := sum_swap ..
    _ = sum bs (fun i => sum as (fun x => sum bs (fun j => sum as (fun y => f x y i j)))) :=
      sum_congr bs (fun _ _ => sum_congr as (fun _ _ => sum_swap ..))
    _ = _ := sum_congr bs (fun _ _ => sum_swap ..)

/-- The discrepancy on any rectangle is the sum of its restrictions to the
ordered pairs of model blocks. -/
theorem rectangle_partition (xs : List α) (b : α → Fin k) (F : α → α → Int)
    (s t : α → Bool) :
    rect xs F s t = sum₂ (List.finRange k)
      (fun i j => rect xs F (restrict b i s) (restrict b j t)) := by
  let pick := fun (x y : α) (i j : Fin k) =>
    if b x = i then (if b y = j then (if s x && t y then F x y else 0) else 0) else 0
  have hPick (x y : α) : sum₂ (List.finRange k) (pick x y) = if s x && t y then F x y else 0 := by
    let c := if s x && t y then F x y else 0
    have row (i : Fin k) : sum (List.finRange k) (pick x y i) = if b x = i then c else 0 := by
      by_cases h : b x = i
      · simp only [pick, h, ↓reduceIte]
        exact (sum_filter_eq (List.finRange k) (vertices_nodup k) (b y) (fun _ => c)).trans
          (if_pos (mem_vertices _))
      · simp [pick, h]
    simp only [sum₂, row]
    exact (sum_filter_eq (List.finRange k) (vertices_nodup k) (b x) (fun _ => c)).trans
      (if_pos (mem_vertices _))
  calc
    _ = sum₂ xs (fun x y => sum₂ (List.finRange k) (pick x y)) :=
      sum_congr _ (fun _ _ => sum_congr _ (fun _ _ => (hPick _ _).symm))
    _ = _ := by
      rw [sum₂_exchange]
      apply sum_congr
      intro i _
      apply sum_congr
      intro j _
      apply sum_congr
      intro x _
      apply sum_congr
      intro y _
      by_cases h : b x = i <;> by_cases h' : b y = j <;> simp [pick, restrict, h, h']

/-- Paper's blockwise discrepancy, with all edge counts doubled. Within a
block every pair of subsets is tested. Across two blocks only the full
rectangle needs to be tested, since the empirical kernel there is nonnegative. -/
def BlockClose (G : Graph n) (b : Fin n → Fin k) (e : Int) : Prop :=
  (∀ i s t, -e ≤ rect (List.finRange n) (fun x y => 2 * bit (G.edge x y) - cell b x y)
        (restrict b i s) (restrict b i t) ∧
      rect (List.finRange n) (fun x y => 2 * bit (G.edge x y) - cell b x y)
        (restrict b i s) (restrict b i t) ≤ e) ∧
    (∀ i j, i ≠ j →
      rect (List.finRange n) (fun x y => 2 * bit (G.edge x y))
        (restrict b i (fun _ => true)) (restrict b j (fun _ => true)) ≤ e)

theorem close_of_blocks (G : Graph n) (b : Fin n → Fin k) (e : Int) (he : 0 ≤ e)
    (h : BlockClose G b e) :
    Close (List.finRange n) (fun x y => 2 * bit (G.edge x y) - cell b x y) ((k : Int)*(k*e)) := by
  intro s t
  let xs := List.finRange n
  let K := fun x y => 2 * bit (G.edge x y) - cell b x y
  have hb (i j : Fin k) : -e ≤ rect xs K (restrict b i s) (restrict b j t) ∧
      rect xs K (restrict b i s) (restrict b j t) ≤ e := by
    by_cases hij : i = j
    · subst j; exact h.1 i s t
    have point (x y : Fin n) :
        0 ≤ (if restrict b i s x && restrict b j t y then K x y else 0) ∧
        (if restrict b i s x && restrict b j t y then K x y else 0) ≤
        (if restrict b i (fun _ => true) x && restrict b j (fun _ => true) y then 2 * bit (G.edge x y) else 0) := by
      by_cases hx : b x = i <;> by_cases hy : b y = j <;>
        cases hs : s x <;> cases ht : t y <;> cases hg : G.edge x y <;> simp_all [restrict, K, cell, bit]
    have hl : 0 ≤ rect xs K (restrict b i s) (restrict b j t) :=
      sum_nonneg _ (fun x _ => sum_nonneg _ (fun y _ => (point x y).1))
    have hh : rect xs K (restrict b i s) (restrict b j t) ≤
        rect xs (fun x y => 2 * bit (G.edge x y))
          (restrict b i (fun _ => true)) (restrict b j (fun _ => true)) :=
      sum_mono _ (fun x _ => sum_mono _ (fun y _ => (point x y).2))
    exact ⟨by omega, Int.le_trans hh (h.2 i j hij)⟩
  change -_ ≤ rect xs K s t ∧ rect xs K s t ≤ _
  rw [rectangle_partition xs b K s t]
  simpa using sum₂_bounds (List.finRange k) _ e hb

theorem size_range (xs : List α) [DecidableEq β] (b : α → β) (i : β) :
    0 ≤ size xs b i ∧ size xs b i ≤ (xs.length : Int) := by
  constructor
  · exact sum_nonneg _ (fun x _ => by
      change 0 ≤ bit (decide (b x = i))
      by_cases h : b x = i <;> simp [h])
  · have h := sum_bounds xs (fun x => bit (decide (b x = i))) 1
      (fun x _ => by
        change -1 ≤ bit (decide (b x = i)) ∧ bit (decide (b x = i)) ≤ 1
        by_cases h : b x = i <;> simp [h])
    simpa [size] using h.2

theorem balanced_moments (xs : List α) (b : α → Fin k) (d : Int)
    (hd : ∀ i, -d ≤ (k : Int) * size xs b i - xs.length ∧ (k : Int) * size xs b i - xs.length ≤ d) :
    let N := (xs.length : Int)
    let P := sum₂ xs (cell b)
    let H := sum xs (fun x => size xs b (b x) * size xs b (b x))
    (-(N*d) ≤ (k : Int)*P - N*N ∧ (k : Int)*P - N*N ≤ N*d) ∧
      (-(N*((k+1)*N*d)) ≤ (k : Int)*k*H - N*N*N ∧ (k : Int)*k*H - N*N*N ≤ N*((k+1)*N*d)) := by
  dsimp only
  let N := (xs.length : Int)
  have hN : 0 ≤ N := by dsimp [N]; omega
  have hk : 0 ≤ (k : Int) := by omega
  let v := fun x => size xs b (b x)
  have p := sum_bounds xs (fun x => (k : Int)*v x - N) d (fun x _ => hd (b x))
  simp only [sum_sub, sum_mul_left, sum_const] at p
  have hq (x : α) : -(((k : Int)+1)*N*d) ≤ ((k : Int)*k)*(v x*v x) - N*N ∧
      ((k : Int)*k)*(v x*v x) - N*N ≤ ((k : Int)+1)*N*d := by
    have h := hd (b x)
    change -d ≤ (k : Int)*v x - N ∧ (k : Int)*v x - N ≤ d at h
    have hv := size_range xs b (b x)
    change 0 ≤ v x ∧ v x ≤ N at hv
    have hu : 0 ≤ (k : Int)*v x + N := Int.add_nonneg (Int.mul_nonneg hk hv.1) hN
    have hvk := Int.mul_le_mul_of_nonneg_left hv.2 hk
    have hc : (k : Int)*v x + N ≤ ((k : Int)+1)*N := by rw [Int.add_mul]; omega
    have hd0 : 0 ≤ d := by omega
    have ha := Int.mul_le_mul_of_nonneg_right h.1 hu
    have hb := Int.mul_le_mul_of_nonneg_right h.2 hu
    have hc' := Int.mul_le_mul_of_nonneg_left hc hd0
    have prod : ((k : Int)*v x - N)*((k : Int)*v x + N) = ((k : Int)*k)*(v x*v x)-N*N := by grind
    rw [prod] at ha hb
    rw [Int.neg_mul] at ha
    simpa only [Int.mul_comm d] using And.intro (Int.le_trans (Int.neg_le_neg hc') ha) (Int.le_trans hb hc')
  have q := sum_bounds xs (fun x => ((k : Int)*k)*(v x*v x)-N*N) _ (fun x _ => hq x)
  simp only [sum_sub, sum_mul_left, sum_const] at q
  rw [model_pairs]
  change (-_ ≤ _ ∧ _ ≤ _) ∧ (-_ ≤ _ ∧ _ ≤ _)
  dsimp [v, N] at p q
  simpa only [Int.mul_assoc] using And.intro p q

end Clustered.Cut
