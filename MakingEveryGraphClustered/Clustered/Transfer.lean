import Clustered.BlockCuts

/-! Rounding a finite uniform common refinement to a partition of the original
graph vertices. The chosen label maximizes the row sum into a fine model
block. All errors count atoms of the refinement and are scaled by two. -/

namespace Clustered.Cut.Transfer

private def mag (z : Int) : Int := if 0 ≤ z then z else -z
private theorem mag_bounds (z : Int) : 0 ≤ mag z ∧ z ≤ mag z ∧ -z ≤ mag z := by
  unfold mag; split <;> omega

private theorem pickMax (xs : List α) (s : α) (f : α → Int) :
    ∃ m, ∀ x ∈ xs, f x ≤ f m := by
  induction xs with
  | nil => exact ⟨s, fun _ h => by simp at h⟩
  | cons a xs ih =>
    obtain ⟨b,hb⟩ := ih
    by_cases h : f a ≤ f b
    · refine ⟨b, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with ht | ht
      · simpa [ht] using h
      · exact hb x ht
    · refine ⟨a, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with ht | ht
      · simp [ht]
      · have := hb x ht; omega

private theorem abs_rows (xs : List α) (K : α → α → Int) (e : Int) (hc : Close xs K e)
    (t : α → Bool) :
    sum xs (fun x => mag (sum xs (fun y => if t y then K x y else 0))) ≤ 2*e := by
  let r := fun x => sum xs (fun y => if t y then K x y else 0)
  let pos := fun x => decide (0 ≤ r x)
  have hsel (s : α → Bool) :
      rect xs K s t = sum xs (fun x => if s x then r x else 0) := by
    apply sum_congr
    intro x _
    cases h : s x <;> simp [h, r]
  have hp := (hc pos t).2
  have hn := (hc (fun x => !(pos x)) t).1
  rw [hsel] at hp hn
  have heq : sum xs (fun x => mag (r x)) = sum xs (fun x => if pos x then r x else 0) -
      sum xs (fun x => if !(pos x) then r x else 0) := by
    rw [← sum_sub]
    apply sum_congr
    intro x _
    by_cases h : 0 ≤ r x <;> simp [pos, mag, h]
  change sum xs (fun x => mag (r x)) ≤ _
  omega

/-- Equal fiber cardinalities give the usual change-of-variables formula
for a function on the original finite vertex set. -/
theorem uniform_pullback (xs : List α) (v : α → Fin n) (d : Int)
    (hv : ∀ i, size xs v i = d) (f : Fin n → Int) :
    sum xs (fun z => f (v z)) = d*sum (List.finRange n) f := by
  let I := List.finRange n
  let F := fun (z : α) (i : Fin n) => if v z = i then f i else 0
  have h₁ (z : α) : sum I (F z) = f (v z) :=
    (sum_filter_eq I (vertices_nodup n) (v z) f).trans (if_pos (mem_vertices _))
  have h₂ (i : Fin n) : sum xs (fun z => F z i) = d*f i := by
    rw [← hv i]
    unfold size
    rw [← sum_mul_right]
    apply sum_congr
    intro z _
    by_cases h : v z = i <;> simp [F, h]
  calc
    _ = sum xs (fun z => sum I (F z)) := sum_congr xs (fun z _ => (h₁ z).symm)
    _ = _ := by rw [sum_swap, ← sum_mul_left]; exact sum_congr _ (fun i _ => h₂ i)

private theorem rect_pullback (xs : List α) (v : α → Fin n) (d : Int)
    (hv : ∀ i, size xs v i = d) (F : Fin n → Fin n → Int) (s t : Fin n → Bool) :
    rect xs (fun x y => F (v x) (v y)) (fun x => s (v x)) (fun y => t (v y)) =
      d*d*rect (List.finRange n) F s t := by
  let j := fun (x y : Fin n) => if s x && t y then F x y else 0
  have h (x : α) := uniform_pullback xs v d hv (j (v x))
  change sum xs (fun x => sum xs (fun y => j (v x) (v y))) = _
  simp only [h, sum_mul_left]
  rw [uniform_pullback xs v d hv (fun x => sum (List.finRange n) (j x))]
  simp only [Int.mul_assoc]
  rfl

private def bad (p q : α → Fin k) (z : α) : Int := if p z = q z then 0 else 1

private theorem row_round_point (m : Int) (rho : Fin k → Int) (i j : Fin k)
    (hmax : ∀ u, rho u ≤ rho j) :
    m * (if i = j then (0 : Int) else 1) ≤
      sum (List.finRange k) (fun u => mag (rho u - (if i = u then m else 0))) := by
  let f := fun u => mag (rho u - (if i = u then m else 0))
  have hf u : 0 ≤ f u := (mag_bounds _).1
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, Int.mul_zero]
    exact sum_nonneg _ (fun u _ => (mag_bounds _).1)
  have hsum : f i + f j ≤ sum (List.finRange k) f := by
    have hle (u : Fin k) : (if i = u then f u else 0) + (if j = u then f u else 0) ≤ f u := by
      by_cases hi : i = u <;> by_cases hj : j = u <;> simp_all
    have h := sum_mono (List.finRange k) (fun u _ => hle u)
    simp only [sum_add, sum_filter_eq _ (vertices_nodup k), mem_vertices, ↓reduceIte] at h
    exact h
  have hi : m - rho i ≤ f i := by have := (mag_bounds (rho i - m)).2.2; simp [f]; omega
  have hj : rho j ≤ f j := by simpa [f, hij] using (mag_bounds (rho j)).2.1
  have h := hmax i
  simp only [hij, ↓reduceIte, Int.mul_one]
  change m ≤ sum (List.finRange k) f
  omega

/-- Finite common-pullback rounding. There are `d` fine atoms above each
vertex and `m` fine atoms of each model colour. If the fine kernels are
cut-close, a label can be assigned to each original vertex. The three
conclusions respectively control the total number of mislabelled atoms,
the block sizes, and all cut discrepancies downstairs. -/
theorem round_uniform (G : Graph n) (xs : List α) (v : α → Fin n) (p : α → Fin k)
    (hk : 0 < k) (d m : Nat) (e : Int)
    (hv : ∀ i, size xs v i = d) (hp : ∀ i, size xs p i = m)
    (hc : Close xs (fun x y => 2*bit (G.edge (v x) (v y)) - cell p x y) e) :
    ∃ (b : Fin n → Fin k) (L : Int), 0 ≤ L ∧ (m : Int)*L ≤ 2*k*e ∧
      (∀ i, -L ≤ (d : Int)*size (List.finRange n) b i - m ∧
        (d : Int)*size (List.finRange n) b i - m ≤ L) ∧
      (∀ s t, -(e + 2*(xs.length : Int)*L) ≤
        (d : Int)*d*rect (List.finRange n) (fun x y => 2*bit (G.edge x y) - cell b x y) s t ∧
        (d : Int)*d*rect (List.finRange n) (fun x y => 2*bit (G.edge x y) - cell b x y) s t ≤
          e + 2*(xs.length : Int)*L) := by
  classical
  let rho := fun (u : Fin n) (i : Fin k) => sum xs (fun y =>
    if p y = i then 2*bit (G.edge u (v y)) else 0)
  have ex (u : Fin n) : ∃ j, ∀ i, rho u i ≤ rho u j := by
    obtain ⟨j, hj⟩ := pickMax (List.finRange k) ⟨0,hk⟩ (rho u)
    exact ⟨j, fun i => hj i (mem_vertices i)⟩
  let b := fun u => (ex u).choose
  let q := fun x => b (v x)
  let K := fun x y => 2*bit (G.edge (v x) (v y)) - cell p x y
  let L := sum xs (bad p q)
  have hn (z : α) : 0 ≤ bad p q z := by unfold bad; split <;> decide
  have hL : 0 ≤ L := sum_nonneg _ (fun z _ => hn z)
  refine ⟨b,L,hL,?_,?_,?_⟩
  · let err := fun x i => mag (rho (v x) i - (if p x = i then (m:Int) else 0))
    have herr (i : Fin k) : sum xs (fun x => err x i) ≤ 2*e := by
      have hrow (x : α) : sum xs (fun y => if decide (p y = i) then K x y else 0) =
          rho (v x) i - (if p x = i then (m:Int) else 0) := by
        have heq (y : α) : (if decide (p y = i) then K x y else 0) =
            (if p y = i then 2*bit (G.edge (v x) (v y)) else 0) -
              (if p x = i then bit (decide (p y = i)) else 0) := by
          by_cases hx : p x = i <;> by_cases hy : p y = i <;> simp_all [K, cell, bit]
        simp only [heq, sum_sub]
        by_cases hx : p x = i <;> simp [hx, rho, ← hp i, size]
      have habs := abs_rows xs K e hc (fun y => decide (p y = i))
      simp only [hrow] at habs
      exact habs
    have hzero (x : α) := row_round_point (m:Int) (rho (v x)) (p x) (q x)
      (ex (v x)).choose_spec
    have htot := sum_mono xs (fun x _ => hzero x)
    change sum xs (fun x => (m:Int)*bad p q x) ≤ sum xs (fun x => sum (List.finRange k) (err x)) at htot
    rw [sum_mul_left, sum_swap] at htot
    have h := sum_mono (List.finRange k) (fun i _ => herr i)
    rw [sum_const, List.length_finRange] at h
    change (m:Int)*sum xs (bad p q) ≤ _
    have he : (k:Int)*(2*e) = 2*k*e := by grind
    rw [he] at h
    exact Int.le_trans htot h
  · intro i
    have h (z : α) :
        -(bad p q z) ≤ bit (decide (q z = i)) - bit (decide (p z = i)) ∧
          bit (decide (q z = i)) - bit (decide (p z = i)) ≤ bad p q z := by
      by_cases h : p z = q z <;> by_cases h' : p z = i <;> by_cases h'' : q z = i <;>
        simp_all [bad, bit]
    have hl := sum_mono xs (fun z _ => (h z).1)
    have hu := sum_mono xs (fun z _ => (h z).2)
    have hneg : sum xs (fun z => -bad p q z) = -L := by
      change sum xs (fun z => -bad p q z) = -sum xs (bad p q)
      simpa using sum_sub xs (fun _ => 0) (bad p q)
    rw [hneg, sum_sub] at hl
    rw [sum_sub] at hu
    have hq' := uniform_pullback xs v d hv (fun u => bit (decide (b u = i)))
    change size xs q i = (d:Int)*size (List.finRange n) b i at hq'
    change -L ≤ size xs q i - size xs p i at hl
    change size xs q i - size xs p i ≤ L at hu
    rw [hq', hp i] at hl hu
    exact ⟨hl,hu⟩
  · intro s t
    let R := fun x y => if s (v x) && t (v y) then cell p x y - cell q x y else 0
    have h (x y : α) : -(bad p q x + bad p q y) ≤ R x y ∧ R x y ≤ bad p q x + bad p q y := by
      unfold R cell bad bit
      by_cases hx : p x = q x <;> by_cases hy : p y = q y <;>
        by_cases hp' : p x = p y <;> by_cases hq' : q x = q y <;>
        cases hs : s (v x) <;> cases ht : t (v y) <;> simp_all
    have hbound : sum₂ xs (fun x y => bad p q x + bad p q y) = 2*(xs.length:Int)*L := by
      simp only [sum₂, sum_add, sum_const, sum_mul_left]
      dsimp [L]
      grind
    have hneg : sum₂ xs (fun x y => -(bad p q x + bad p q y)) = -(2*(xs.length:Int)*L) := by
      rw [← hbound]
      have hh (u : α → Int) : sum xs (fun x => -u x) = -sum xs u := by
        simpa using sum_sub xs (fun _ => 0) u
      simp only [sum₂, hh]
    have hl := sum_mono xs (fun x _ => sum_mono xs (fun y _ => (h x y).1))
    have hu := sum_mono xs (fun x _ => sum_mono xs (fun y _ => (h x y).2))
    change sum₂ xs (fun x y => -(bad p q x + bad p q y)) ≤ sum₂ xs R at hl
    change sum₂ xs R ≤ sum₂ xs (fun x y => bad p q x + bad p q y) at hu
    rw [hneg] at hl
    rw [hbound] at hu
    have hh := hc (fun x => s (v x)) (fun x => t (v x))
    have heq : (d:Int)*d*rect (List.finRange n) (fun x y => 2*bit (G.edge x y)-cell b x y) s t =
        rect xs K (fun x => s (v x)) (fun x => t (v x)) + sum₂ xs R := by
      rw [← rect_pullback xs v d hv]
      simp only [rect, sum₂, ← sum_add]
      apply sum_congr
      intro x _
      apply sum_congr
      intro y _
      simp only [R,K,q,cell]
      split <;> omega
    rw [heq]
    change -e ≤ rect xs K _ _ ∧ rect xs K _ _ ≤ e at hh
    omega

private theorem length_from_fibers (xs : List α) (v : α → Fin n) (d : Nat)
    (hv : ∀ i, size xs v i = d) : (xs.length : Int) = (n:Int)*d := by
  have h := uniform_pullback xs v d hv (fun _ => 1)
  simp only [sum_const, Int.mul_one, List.length_finRange] at h
  rw [h, Int.mul_comm]

/-- The loss from rounding depends only on the number of model blocks. In
normalized form the block-size errors are at most `2 k³ e/N²` and all
rectangle errors are at most `(1+4 k²)e/N²`, where `N = nd` is the fine
space size and the size error being tested is `k |V_i|/n - 1`. -/
theorem round_scaled (G : Graph n) (xs : List α) (v : α → Fin n) (p : α → Fin k)
    (hk : 0 < k) (d m : Nat) (e : Int)
    (hv : ∀ i, size xs v i = d) (hp : ∀ i, size xs p i = m)
    (hc : Close xs (fun x y => 2*bit (G.edge (v x) (v y)) - cell p x y) e) :
    ∃ b : Fin n → Fin k,
      (∀ i, -(2*(k:Int)^3*e) ≤ ((n:Int)*d*d)*((k:Int)*size (List.finRange n) b i - n) ∧
        ((n:Int)*d*d)*((k:Int)*size (List.finRange n) b i - n) ≤ 2*(k:Int)^3*e) ∧
      (∀ s t, -((1+4*(k:Int)^2)*e) ≤
        (d:Int)*d*rect (List.finRange n) (fun x y => 2*bit (G.edge x y)-cell b x y) s t ∧
        (d:Int)*d*rect (List.finRange n) (fun x y => 2*bit (G.edge x y)-cell b x y) s t ≤
          (1+4*(k:Int)^2)*e) := by
  obtain ⟨b,L,_,hL,hs,hr⟩ := round_uniform G xs v p hk d m e hv hp hc
  have hn := length_from_fibers xs v d hv
  have hm := length_from_fibers xs p m hp
  have hkm : (k:Int)*m = (n:Int)*d := hm.symm.trans hn
  have hk' : 0 ≤ (k:Int) := by omega
  have hN : 0 ≤ (xs.length:Int) := by omega
  have hkL := Int.mul_le_mul_of_nonneg_left hL hk'
  have hkkL := Int.mul_le_mul_of_nonneg_left hkL hk'
  have hb : (xs.length:Int)*L ≤ 2*(k:Int)^2*e := by
    rw [hm, Int.mul_assoc]
    have he : (k:Int)*(2*k*e) = 2*(k:Int)^2*e := by grind
    rw [← he]
    exact hkL
  refine ⟨b, ?_, ?_⟩
  · intro i
    have hw : 0 ≤ (xs.length:Int)*k := Int.mul_nonneg hN hk'
    have h₁ := Int.mul_le_mul_of_nonneg_left (hs i).1 hw
    have h₂ := Int.mul_le_mul_of_nonneg_left (hs i).2 hw
    have eq₁ : ((xs.length:Int)*k)*((d:Int)*size (List.finRange n) b i-m) =
        ((n:Int)*d*d)*((k:Int)*size (List.finRange n) b i-n) := by
      rw [hn]
      have he : ((n:Int)*d*k)*((d:Int)*size (List.finRange n) b i-m) =
          ((n:Int)*d)*((d:Int)*((k:Int)*size (List.finRange n) b i) - (k:Int)*m) := by grind
      rw [he,hkm]
      grind
    have eq₂ : ((xs.length:Int)*k)*L = (k:Int)*((k:Int)*((m:Int)*L)) := by rw [hm]; grind
    have eq₃ : (k:Int)*((k:Int)*(2*k*e)) = 2*(k:Int)^3*e := by grind
    rw [Int.mul_neg, eq₂, eq₁] at h₁
    rw [eq₂,eq₁] at h₂
    rw [eq₃] at hkkL
    omega
  · intro s t
    have h := hr s t
    have he : (1+4*(k:Int)^2)*e = e+2*(2*(k:Int)^2*e) := by grind
    rw [he]
    rw [Int.mul_assoc (2:Int) (xs.length:Int)] at h
    omega

end Clustered.Cut.Transfer
