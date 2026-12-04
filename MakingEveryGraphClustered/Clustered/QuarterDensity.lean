import Clustered.Converse
import Clustered.Runtime

namespace Clustered.Cut

theorem paths_crude (G : Graph n) : G.paths ≤ n^3 := by
  have h (x y z : Fin n) : p3 G.edge x y z ≤ 1 := by
    unfold p3
    split <;> first | decide | (split <;> decide)
  have ht := sum_mono (List.finRange n) (fun x _ => sum_mono (List.finRange n) (fun y _ =>
    sum_mono (List.finRange n) (fun z _ => h x y z)))
  simp only [G.ordered_paths, sum_const, List.length_finRange, Int.mul_one] at ht
  have he : (n:Int)*((n:Int)*n) = ((n^3:Nat):Int) := by simp only [Int.natCast_pow]; grind
  rw [he] at ht
  omega

theorem tau_crude (G : Graph n) : G.tau ≤ n^2 := by
  have hs := G.tau_le (fun i => (singletonLabels n)[i])
  change G.tau ≤ vectorCost G (singletonLabels n) at hs
  rw [singleton_cost] at hs
  have he := G.edges_le_visits
  have hp := pairVisits_formula (List.finRange n)
  simp only [List.length_finRange] at hp
  omega

/-- Changing an error by a multiplier between 0 and c n^q raises its
little-o degree by q. -/
theorem Small.mulBounded {p f} (hf : Small p f) (q c : Nat) (g : Nat → Int)
    (hg : ∀ n, 0 ≤ g n ∧ g n ≤ (c:Int)*(n:Int)^q) :
    Small (p+q) (fun n => f n*g n) := by
  intro r
  obtain ⟨N,hN⟩ := hf (r*c)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  simp only [Int.natCast_mul] at h
  have hnq : 0 ≤ (n:Int)^q := Int.pow_nonneg (by omega)
  have hl := Int.mul_le_mul_of_nonneg_right h.1 hnq
  have hu := Int.mul_le_mul_of_nonneg_right h.2 hnq
  have hr : 0 ≤ (r:Int) := by omega
  have he : (r:Int)*(f n*g n) = (r:Int)*f n*g n := by grind
  have he' : ((r:Int)*c*f n)*(n:Int)^q = ((r:Int)*f n)*((c:Int)*(n:Int)^q) := by grind
  rw [he, Int.pow_add]
  rw [Int.neg_mul,he'] at hl
  rw [he'] at hu
  have hnp : 0 ≤ (n:Int)^p := Int.pow_nonneg (by omega)
  have hprod := Int.mul_nonneg hnp hnq
  by_cases hf' : 0 ≤ (r:Int)*f n
  · have ha := Int.mul_nonneg hf' (hg n).1
    have hb := Int.mul_le_mul_of_nonneg_left (hg n).2 hf'
    omega
  · have hneg : (r:Int)*f n ≤ 0 := by omega
    have ha := Int.mul_nonpos_of_nonpos_of_nonneg hneg (hg n).1
    have hb := Int.mul_le_mul_of_nonpos_left hneg (hg n).2
    omega

theorem RelativelySharp.absolute (G : (n : Nat) → Graph n) (hs : RelativelySharp G) :
    Small 4 (fun n => (n:Int)*(G n).paths - ((G n).tau:Int)^2) := by
  intro r
  obtain ⟨N, hN⟩ := hs r
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have ht := (G n).tau_bound
  have hc := paths_crude (G n)
  have hle := Nat.le_trans h (Nat.mul_le_mul_left n hc)
  have hh : (r:Int)*((n:Int)*(G n).paths-((G n).tau:Int)^2) ≤ (n:Int)*((n:Int)^3) := by
    have hh : ((r*(n*(G n).paths-(G n).tau^2):Nat):Int) ≤ ((n*n^3:Nat):Int) := by omega
    simpa only [Int.natCast_mul, Int.ofNat_sub ht, Int.natCast_pow] using hh
  have nonneg : 0 ≤ (n:Int)*(G n).paths-((G n).tau:Int)^2 := by
    have ht' : (((G n).tau^2:Nat):Int) ≤ ((n*(G n).paths:Nat):Int) := by omega
    simp only [Int.natCast_pow, Int.natCast_mul] at ht'
    omega
  have hprod := Int.mul_nonneg (a := (r:Int)) (by omega) nonneg
  have hn4 : 0 ≤ (n:Int)^4 := Int.pow_nonneg (by omega)
  have eq : (n:Int)*((n:Int)^3) = (n:Int)^4 := by grind
  rw [eq] at hh
  exact ⟨Int.le_trans (by omega) hprod, hh⟩

/-- Remove the common factor n from numerator and scale for n ≥ 1. -/
theorem Small.lower {p f} (hf : Small (p+1) (fun n => (n:Int)*f n)) : Small p f := by
  intro r
  obtain ⟨N, hN⟩ := hf r
  refine ⟨max N 1, fun n hn => ?_⟩
  have h := hN n (by omega)
  have hn' : 0 < (n:Int) := by omega
  have eq : (r:Int)*((n:Int)*f n) = (n:Int)*((r:Int)*f n) := by grind
  rw [eq, Int.pow_succ, Int.mul_comm ((n:Int)^p) n, ← Int.mul_neg] at h
  exact ⟨Int.le_of_mul_le_mul_left h.1 hn',Int.le_of_mul_le_mul_left h.2 hn'⟩

theorem quarter_paths (G : (n : Nat) → Graph n)
    (ht : Small 2 (fun n => 4*((G n).tau:Int) - (n:Int)^2)) (hs : RelativelySharp G) :
    Small 3 (fun n => 16*((G n).paths:Int) - (n:Int)^3) := by
  let g := fun n : Nat => 4*((G n).tau:Int)+(n:Int)^2
  have hg (n : Nat) : 0 ≤ g n ∧ g n ≤ 5*(n:Int)^2 := by
    have hh := tau_crude (G n)
    have hc : ((G n).tau:Int) ≤ ((n^2 : Nat):Int) := by omega
    rw [Int.natCast_pow] at hc
    dsimp [g]
    omega
  have hSq := ht.mulBounded 2 5 g hg
  have hGap := (hs.absolute G).scale 16
  have hh := hGap.add hSq
  apply Small.lower
  have eq : (fun n : Nat => (n:Int)*(16*((G n).paths:Int)-(n:Int)^3)) =
      (fun n : Nat => 16*((n:Int)*(G n).paths-((G n).tau:Int)^2) +
        (4*((G n).tau:Int)-(n:Int)^2)*g n) := by
    funext n
    dsimp [g]
    grind
  rw [eq]
  exact hh

end Clustered.Cut
