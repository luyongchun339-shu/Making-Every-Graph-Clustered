import Clustered.PaperIdentity
import Clustered.Converse

/-! Quantitative necessary conditions at every local minimum. The final
equivalence expresses the variance and neutrality terms directly for graph
sequences, with the epsilon quantifiers written using integer reciprocals. -/
namespace Clustered

def Graph.totalChange (G : Graph n) (b : Partition n) : Int :=
  sum (List.finRange n) (G.weightedDelta b) + 2*G.internalErrors b

def Graph.degreeDeviation (G : Graph n) (b : Partition n) : Int :=
  sum (List.finRange n) (fun x => ((n : Int)*G.degreeError b x - 2*(G.cost b : Int))^2)

private theorem square_nonnegative (x : Int) : 0 ≤ x^2 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem Graph.totalChange_nonneg (G : Graph n) (b : Partition n) (hl : G.LocalOptimal b) :
    0 ≤ G.totalChange b := by
  have hm := sum_nonneg (List.finRange n) (fun v _ => G.weightedDelta_nonneg b hl v)
  have ha := G.internal_nonneg b
  unfold Graph.totalChange
  omega

theorem Graph.deviation_nonneg (G : Graph n) (b : Partition n) : 0 ≤ G.degreeDeviation b :=
  sum_nonneg _ (fun _ _ => square_nonnegative _)

/-- Uniform finite bounds on the total weighted changes and degree dispersion
in terms of nP-c². -/
theorem Graph.near_equality_bounds (G : Graph n) (b : Partition n) (hl : G.LocalOptimal b)
    (hn : 0 < n) :
    (n:Int)*G.totalChange b ≤ 4*G.gap b ∧ G.degreeDeviation b ≤ 4*(n:Int)*G.gap b := by
  have he := G.decomposition b
  change 4*(n:Int)*G.gap b = (n:Int)^2*G.totalChange b + G.degreeDeviation b at he
  have hN : 0 < (n:Int) := by omega
  have hs := Int.mul_nonneg (square_nonnegative (n:Int)) (G.totalChange_nonneg b hl)
  have hd := G.deviation_nonneg b
  constructor
  · apply Int.le_of_mul_le_mul_left (a := (n:Int)) _ hN
    have h₁ : (n:Int)*((n:Int)*G.totalChange b) = (n:Int)^2*G.totalChange b := by grind
    have h₂ : (n:Int)*(4*G.gap b) = 4*(n:Int)*G.gap b := by grind
    rw [h₁,h₂]; omega
  · omega

/-- A finite Chebyshev/Markov bound. The filter selects exactly the exceptional
vertices on which the nonnegative quantity reaches the indicated threshold. -/
private theorem exceptional_bound (xs : List α) (f : α → Int) (t : Int)
    (hf : ∀ x ∈ xs, 0 ≤ f x) :
    t * ((xs.filter (fun x => decide (t ≤ f x))).length : Int) ≤ sum xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hf x (by simp)
    have ht := ih (fun z hz => hf z (by simp [hz]))
    by_cases h : t ≤ f x <;> simp [h, Int.mul_add] <;> omega

/-- Disagreement-degree tail and operation-cost tail at any local minimum.
Both estimates hold for every integer threshold t. -/
theorem Graph.exceptional_vertices (G : Graph n) (b : Partition n) (hl : G.LocalOptimal b)
    (hn : 0 < n) (t : Int) (op : Op) :
    t * (((List.finRange n).filter (fun v =>
       decide (t ≤ ((n:Int)*G.degreeError b v - 2*(G.cost b:Int))^2))).length : Int) ≤
        4*(n:Int)*G.gap b ∧
    (n:Int) * (t * (((List.finRange n).filter (fun v => decide (t ≤ G.delta b op v))).length : Int)) ≤
        4*G.gap b := by
  have ⟨hs,hv⟩ := G.near_equality_bounds b hl hn
  constructor
  · exact Int.le_trans (exceptional_bound _ _ _ (fun _ _ => square_nonnegative _)) hv
  · have hd (j : Op) (v : Fin n) : 0 ≤ G.delta b j v := by
      have := hl v j
      unfold Graph.delta
      omega
    have hb := exceptional_bound (List.finRange n) (G.delta b op) t (fun x _ => hd op x)
    have hw := sum_nonneg (List.finRange n) (f := fun x => G.weightedDelta b x - G.delta b op x)
      (fun x _ => by have := hd .newBlock x; have := hd .join x; have := hd .split x; have := hd .single x
                     change 0 ≤ G.weightedDelta b x - G.delta b op x
                     unfold Graph.weightedDelta; cases op <;> omega)
    rw [sum_sub] at hw
    have ha := G.internal_nonneg b
    have ht : t * (((List.finRange n).filter (fun v => decide (t ≤ G.delta b op v))).length : Int) ≤
       G.totalChange b := by unfold Graph.totalChange; omega
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left ht (by omega)) hs

/-- For a nonnegative sequence F, this is exactly F(n) = o(n^p). -/
def SmallNonnegative (p : Nat) (F : Nat → Int) : Prop :=
  ∀ m : Nat, ∃ N, ∀ n ≥ N, (m : Int) * F n ≤ (n : Int)^p

/-- A sequence of local minima has nP-c² = o(n⁴) exactly when the sum of
weighted changes plus 2a is o(n³) and the centered squared disagreement
degrees (with denominators cleared) sum to o(n⁵). -/
theorem near_equality_iff (G : (n : Nat) → Graph n) (b : (n : Nat) → Partition n)
    (hl : ∀ n, (G n).LocalOptimal (b n)) :
    SmallNonnegative 4 (fun n => (G n).gap (b n)) ↔
    SmallNonnegative 3 (fun n => (G n).totalChange (b n)) ∧
    SmallNonnegative 5 (fun n => (G n).degreeDeviation (b n)) := by
  constructor
  · intro h
    have hb (m : Nat) : ∃ N, ∀ n ≥ N,
        (m:Int) * (G n).totalChange (b n) ≤ (n:Int)^3 ∧
        (m:Int) * (G n).degreeDeviation (b n) ≤ (n:Int)^5 := by
      obtain ⟨N,hN⟩ := h (4*m)
      refine ⟨N+1, fun n hn => ?_⟩
      have hh := hN n (by omega)
      change ((4*m:Nat):Int)*(G n).gap (b n) ≤ _ at hh
      simp only [Int.natCast_mul, Int.cast_ofNat_Int] at hh
      have hpos : 0 < (n:Int) := by omega
      have ⟨hs,hv⟩ := (G n).near_equality_bounds (b n) (hl n) (by omega)
      constructor
      · apply Int.le_of_mul_le_mul_left (a := (n:Int)) _ hpos
        calc
          _ = (m:Int)*((n:Int)*(G n).totalChange (b n)) := by grind
          _ ≤ (m:Int)*(4*(G n).gap (b n)) := Int.mul_le_mul_of_nonneg_left hs (by omega)
          _ = 4*(m:Int)*(G n).gap (b n) := by grind
          _ ≤ (n:Int)^4 := hh
          _ = _ := by grind
      · calc
          _ ≤ (m:Int)*(4*(n:Int)*(G n).gap (b n)) := Int.mul_le_mul_of_nonneg_left hv (by omega)
          _ = (n:Int)*(4*(m:Int)*(G n).gap (b n)) := by grind
          _ ≤ (n:Int)*(n:Int)^4 := Int.mul_le_mul_of_nonneg_left hh (by omega)
          _ = _ := by grind
    exact ⟨fun m => let ⟨N,hN⟩ := hb m; ⟨N,fun n hn => (hN n hn).1⟩,
           fun m => let ⟨N,hN⟩ := hb m; ⟨N,fun n hn => (hN n hn).2⟩⟩
  · rintro ⟨hs,hv⟩ m
    obtain ⟨N₁,h₁⟩ := hs m
    obtain ⟨N₂,h₂⟩ := hv m
    refine ⟨max N₁ N₂ + 1, fun n hn => ?_⟩
    have hpos : 0 < (n:Int) := by omega
    have hh₁ := h₁ n (by omega)
    have hh₂ := h₂ n (by omega)
    have he := (G n).decomposition (b n)
    change 4*(n:Int)*(G n).gap (b n) =
        (n:Int)^2*(G n).totalChange (b n) + (G n).degreeDeviation (b n) at he
    apply Int.le_of_mul_le_mul_left (a := (n:Int)) _ hpos
    have hd : 4*((n:Int)*((m:Int)*(G n).gap (b n))) ≤ 2*(n:Int)^5 := by
      calc
        _ = (m:Int)*(4*(n:Int)*(G n).gap (b n)) := by grind
        _ = (n:Int)^2*((m:Int)*(G n).totalChange (b n)) + (m:Int)*(G n).degreeDeviation (b n) := by rw [he]; grind
        _ ≤ (n:Int)^2*(n:Int)^3 + (n:Int)^5 :=
          Int.add_le_add (Int.mul_le_mul_of_nonneg_left hh₁ (square_nonnegative _)) hh₂
        _ = _ := by grind
    have hpow : 0 ≤ (n:Int)^5 := Int.le_of_lt (Int.pow_pos hpos)
    have heq : (n:Int)*(n:Int)^4 = (n:Int)^5 := by grind
    change (n:Int)*((m:Int)*(G n).gap (b n)) ≤ (n:Int)*(n:Int)^4
    rw [heq]
    omega

private theorem triple_upper (G : Graph n) : (G.paths : Int) ≤ (n:Int)^3 := by
  let X := List.finRange n
  have ht (x y z : Fin n) : 0 ≤ 1 - p3 G.edge x y z := by
    unfold p3
    split <;> first | decide | (split <;> decide)
  have hh := sum_nonneg X (f := fun x => sum X (fun y => sum X (fun z => 1 - p3 G.edge x y z)))
    (fun x _ => sum_nonneg X (fun y _ => sum_nonneg X (fun z _ => ht x y z)))
  simp only [sum_sub, sum_const, Int.mul_one, X, List.length_finRange, G.ordered_paths] at hh
  have he : (n:Int)*((n:Int)*(n:Int)) = (n:Int)^3 := by grind
  rw [he] at hh
  omega

/-- The multiplicative near-equality assumption in Theorem 1.3 implies the
two degree and local-move conditions for the chosen globally optimal
partitions. The converse graph-structure implication is a further question
for this formalization. -/
theorem necessary_from_relative (G : (n : Nat) → Graph n) (h : Cut.RelativelySharp G) :
    SmallNonnegative 3 (fun n => (G n).totalChange (G n).optimum) ∧
    SmallNonnegative 5 (fun n => (G n).degreeDeviation (G n).optimum) := by
  apply (near_equality_iff G (fun n => (G n).optimum) (fun n => (G n).optimum_local)).mp
  intro m
  obtain ⟨N,hN⟩ := h m
  refine ⟨N, fun n hn => ?_⟩
  have hh := hN n hn
  have hb := (G n).tau_bound
  have hu := Int.mul_le_mul_of_nonneg_left (triple_upper (G n)) (show 0 ≤ (n:Int) by omega)
  have he : (n:Int)*(n:Int)^3 = (n:Int)^4 := by grind
  rw [he] at hu
  change (m:Int)*((n:Int)*((G n).paths:Int)-((G n).tau:Int)^2) ≤ (n:Int)^4
  apply Int.le_trans _ hu
  have hp : ((m * (n * (G n).paths - (G n).tau ^ 2):Nat):Int) ≤ ((n * (G n).paths:Nat):Int) := by omega
  simpa only [Int.natCast_mul, Int.ofNat_sub hb, Int.natCast_pow] using hp

end Clustered
