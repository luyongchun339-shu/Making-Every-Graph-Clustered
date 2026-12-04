import Clustered.QuarterCut
import Clustered.Converse

namespace Clustered.Quarter
open Cut

private def amplitude (G : Graph n) (a : (Fin n → Bool) × (Fin n → Bool)) : Nat :=
  (rect (List.finRange n) (signed G) a.1 a.2).natAbs

private theorem amplitude_le (G : Graph n) (a : (Fin n → Bool) × (Fin n → Bool)) :
    amplitude G a ≤ n*n := by
  have h := sum₂_bounds (List.finRange n)
    (fun x y => if a.1 x && a.2 y then signed G x y else 0) 1
    (fun x y => by rcases signed_values G x y with h | h <;> simp [h] <;> split <;> decide)
  simp only [List.length_finRange, Int.mul_one] at h
  change -((n:Int)*n) ≤ rect (List.finRange n) (signed G) a.1 a.2 ∧ _ at h
  change _ ∧ rect (List.finRange n) (signed G) a.1 a.2 ≤ (n:Int)*n at h
  unfold amplitude
  have he : ((n*n:Nat):Int) = (n:Int)*n := by simp
  omega

private noncomputable def largest (G : Graph n) : (Fin n → Bool) × (Fin n → Bool) :=
  Classical.choose (exists_minimizer (fun a => n*n - amplitude G a) (fun _ => false, fun _ => false))

private theorem largest_spec (G : Graph n) (s t : Fin n → Bool) :
    amplitude G (s,t) ≤ amplitude G (largest G) := by
  have hm := Classical.choose_spec (exists_minimizer (fun a => n*n - amplitude G a) (fun _ => false, fun _ => false)) (s,t)
  change n*n - amplitude G (largest G) ≤ n*n - amplitude G (s,t) at hm
  have := amplitude_le G (s,t)
  have := amplitude_le G (largest G)
  omega

private theorem square_le {x c : Int} (hc : 0 ≤ c) (h : x*x ≤ c*c) : -c ≤ x ∧ x ≤ c := by
  constructor
  · apply Classical.byContradiction
    intro hh
    have hm := Int.mul_pos (a := -x-c) (b := -x+c) (by omega) (by omega)
    have he : (-x-c)*(-x+c) = x*x-c*c := by grind
    rw [he] at hm
    omega
  · apply Classical.byContradiction
    intro hh
    have hm := Int.mul_pos (a := x-c) (b := x+c) (by omega) (by omega)
    have he : (x-c)*(x+c) = x*x-c*c := by grind
    rw [he] at hm
    omega

/-- Convert the two-parameter perturbation estimate to uniform cut convergence. -/
theorem one_block_of_trace (G : (n : Nat) → Graph n) (E : Nat → Int)
    (hL : ∀ n, Lower (List.finRange n) (signed (G n)) (E n))
    (hE : Small 2 E)
    (hT : Small 3 (fun n => traceCube (List.finRange n) (signed (G n)))) :
    PropertyQ G 1 := by
  let e (n : Nat) := amplitude (G n) (largest (G n))
  have he : Small 2 (fun n => (e n:Int)) := by
    intro r
    let m := 2*r*r
    obtain ⟨M,hM⟩ := hT (m*m)
    obtain ⟨N,hN⟩ := hE ((m+1)*(m+1))
    refine ⟨max M N, fun n hn => ?_⟩
    let a := largest (G n)
    let z := rect (List.finRange n) (signed (G n)) a.1 a.2
    have hu := cut_from_trace (List.finRange n) (signed (G n)) (signed_symm _) (signed_values _)
      (E n) m (hL n) (by omega) a.1 a.2
    have ht := (hM n (by omega)).2
    have hd := (hN n (by omega)).2
    simp only [Int.natCast_add, Int.natCast_one, Int.natCast_mul] at ht hd
    change (m:Int)*m*traceCube (List.finRange n) (signed (G n)) ≤ (n:Int)^3 at ht
    change ((m:Int)+1)*((m:Int)+1)*E n ≤ (n:Int)^2 at hd
    simp only [List.length_finRange] at hu
    change (2*(m:Int))*(z*z) ≤ (n:Int)*(_+_+(n:Int)*_) at hu
    have hn' : 0 ≤ (n:Int) := by omega
    have hmd := Int.mul_le_mul_of_nonneg_left hd hn'
    have hn₃ : (n:Int)*(n:Int)^2 = (n:Int)^3 := by grind
    rw [hn₃] at hmd
    have hsum : (m:Int)*m*traceCube (List.finRange n) (signed (G n)) + (n:Int)^3 +
        (n:Int)*(((m:Int)+1)*((m:Int)+1)*E n) ≤ 3*(n:Int)^3 := by omega
    have hup := Int.le_trans hu (Int.mul_le_mul_of_nonneg_left hsum hn')
    have hleft : (2*(m:Int))*(z*z) = 4*(((r:Int)*z)*((r:Int)*z)) := by
      simp only [m,Int.natCast_mul,Int.cast_ofNat_Int]; grind
    have hright : (n:Int)*(3*(n:Int)^3) = 3*((n:Int)^2*(n:Int)^2) := by grind
    rw [hleft, hright] at hup
    have hh : 0 ≤ (n:Int)^2 := Int.pow_nonneg hn'
    have hh' := Int.mul_nonneg hh hh
    have hz := square_le hh (show ((r:Int)*z)*((r:Int)*z) ≤ (n:Int)^2*(n:Int)^2 by omega)
    have hp : (e n:Int) = (z.natAbs:Int) := rfl
    change -((n:Int)^2) ≤ (r:Int)*(e n:Int) ∧ (r:Int)*(e n:Int) ≤ (n:Int)^2
    by_cases h : 0 ≤ z
    · have eq : (e n:Int) = z := by omega
      simpa [eq] using hz
    · have eq : (e n:Int) = -z := by omega
      rw [eq, Int.mul_neg]; omega
  refine ⟨fun _ _ => 0, fun _ => 0, e, ?_, he, 0, fun n _ => ?_⟩
  · intro r; exact ⟨0, fun n _ => by simp [Int.pow_succ]⟩
  constructor
  · intro i
    have hi : i = 0 := Fin.ext (by omega)
    simp [size, hi, bit, sum_const]
  constructor
  · intro i s t
    have hi : i = 0 := Fin.ext (by omega)
    have hmax := largest_spec (G n) s t
    let z := rect (List.finRange n) (signed (G n)) s t
    change z.natAbs ≤ e n at hmax
    have hneg : rect (List.finRange n) (fun x y => 2*bit ((G n).edge x y) - 1) s t = -z := by
      change sum₂ _ _ = -sum₂ _ _
      have heq (x y : Fin n) :
          (if s x && t y then 2*bit ((G n).edge x y)-1 else 0) =
          (-1:Int)*(if s x && t y then signed (G n) x y else 0) := by
        by_cases h : s x && t y <;> simp [h,signed] <;> omega
      simp only [sum₂,heq,sum_mul_left]
      simp
    have hr (u : Fin n → Bool) : restrict (fun _ : Fin n => (0:Fin 1)) i u = u := by funext x; simp [restrict,hi]
    simpa only [hr,cell,decide_true,bit_true,hneg] using
      (show -(e n:Int) ≤ -z ∧ -z ≤ (e n:Int) by omega)
  · intro i j hij
    exact False.elim (hij (Fin.ext (by omega)))

end Clustered.Quarter
