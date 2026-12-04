import Clustered.BlockCuts
import Clustered.CutCost

/-! The sufficient direction of the asymptotic structure theorem, for actual
graph sequences. Integer little-o estimates avoid dependencies on real
analysis. Bounds for all integer precisions are equivalent to the usual
epsilon definition. -/

namespace Clustered.Cut

def Small (p : Nat) (f : Nat → Int) : Prop :=
  ∀ r : Nat, ∃ N : Nat, ∀ n : Nat, n ≥ N →
    -((n : Int)^p) ≤ (r : Int)*f n ∧ (r : Int)*f n ≤ (n : Int)^p

theorem Small.add {p f g} (hf : Small p f) (hg : Small p g) :
    Small p (fun n => f n + g n) := by
  intro r
  obtain ⟨N, hN⟩ := hf (2*r)
  obtain ⟨M, hM⟩ := hg (2*r)
  refine ⟨max N M, fun n hn => ?_⟩
  have h := hN n (by omega)
  have h' := hM n (by omega)
  simp only [Int.natCast_mul, Int.mul_assoc] at h h'
  simp only [Int.mul_add]
  omega

theorem Small.scale {p f} (hf : Small p f) (c : Nat) : Small p (fun n => (c : Int)*f n) := by
  intro r
  obtain ⟨N, h⟩ := hf (r*c)
  refine ⟨N, fun n hn => ?_⟩
  simpa only [Int.natCast_mul, Int.mul_assoc] using h n hn

theorem Small.raise {p f} (hf : Small p f) : Small (p+1) (fun n => (n : Int)*f n) := by
  intro r
  obtain ⟨N, h⟩ := hf r
  refine ⟨N, fun n hn => ?_⟩
  have hn' : 0 ≤ (n : Int) := by omega
  have hl := Int.mul_le_mul_of_nonneg_right (h n hn).1 hn'
  have hu := Int.mul_le_mul_of_nonneg_right (h n hn).2 hn'
  simp only [Int.pow_succ, Int.neg_mul] at *
  have eq : (r:Int)*((n:Int)*f n) = ((r:Int)*f n)*n := by grind
  rw [eq]
  exact ⟨hl, hu⟩

theorem small_one : Small 1 (fun _ => 1) := by
  intro r
  exact ⟨r, fun n hn => by simp [Int.pow_succ]; omega⟩

theorem Small.dominate {p f g} (hg : Small p g) (N : Nat)
    (h : ∀ n ≥ N, -g n ≤ f n ∧ f n ≤ g n) : Small p f := by
  intro r
  obtain ⟨M, hM⟩ := hg r
  refine ⟨max M N, fun n hn => ?_⟩
  have hu := (hM n (by omega)).2
  have hl := (h n (by omega)).1
  have hh := (h n (by omega)).2
  have hr : 0 ≤ (r : Int) := by omega
  have ha := Int.mul_le_mul_of_nonneg_left hl hr
  have hb := Int.mul_le_mul_of_nonneg_left hh hr
  rw [Int.mul_neg] at ha
  omega

/-- The paper's three conditions. The two nonnegative error sequences control
`k |V_i| - n` and the doubled edge discrepancies respectively. -/
def PropertyQ (G : (n : Nat) → Graph n) (k : Nat) : Prop :=
  ∃ (b : (n : Nat) → Fin n → Fin k) (d e : Nat → Nat),
    Small 1 (fun n => (d n : Int)) ∧ Small 2 (fun n => (e n : Int)) ∧
    ∃ N, ∀ n ≥ N,
      (∀ i, -(d n : Int) ≤ (k : Int)*size (List.finRange n) (b n) i - n ∧
        (k : Int)*size (List.finRange n) (b n) i - n ≤ d n) ∧ BlockClose (G n) (b n) (e n)

theorem finite_balanced_bounds (G : Graph n) (b : Fin n → Fin k) (d e : Nat)
    (hsize : ∀ i, -(d : Int) ≤ (k : Int)*size (List.finRange n) b i - n ∧
      (k : Int)*size (List.finRange n) b i - n ≤ d)
    (hblock : BlockClose G b e) :
    let N := (n : Int)
    let K := (k : Int)
    let E := K*(K*e)
    let A := K*(9*E + 2*N) + N*d
    let B := (K*K)*(12*N*E + 8*N*N) + N*((K+1)*N*d)
    (-A ≤ 4*K*(G.tau : Int) - N^2 ∧ 4*K*(G.tau : Int) - N^2 ≤ A) ∧
      (-B ≤ 16*(K*K)*(G.paths : Int) - N^3 ∧ 16*(K*K)*(G.paths : Int) - N^3 ≤ B) := by
  let E := (k : Int)*((k : Int)*(e : Int))
  have hc := close_of_blocks G b e (by omega) hblock
  have ht := tau_cut G b E hc
  have hp := paths_cut G b E hc
  have hm := balanced_moments (List.finRange n) b d (by simpa using hsize)
  simp only [List.length_finRange] at hm
  have hk : 0 ≤ (k : Int) := by omega
  have hkk := Int.mul_nonneg hk hk
  have he : 0 ≤ (e : Int) := by omega
  have hn : 0 ≤ (n : Int) := by omega
  have hE : 0 ≤ E := Int.mul_nonneg hk (Int.mul_nonneg hk he)
  have hNN := Int.mul_nonneg hn hn
  have ht₁ := Int.mul_le_mul_of_nonneg_left ht.1 hk
  have ht₂ := Int.mul_le_mul_of_nonneg_left ht.2 hk
  have hp₁ := Int.mul_le_mul_of_nonneg_left hp.1 hkk
  have hp₂ := Int.mul_le_mul_of_nonneg_left hp.2 hkk
  have hta : E ≤ 9*E + 2*n := by omega
  have hpa : 12*(n:Int)*E ≤ 12*(n:Int)*E + 8*n*n := by
    have h : 8*(n:Int)*n = 8*((n:Int)*n) := by grind
    rw [h]; omega
  have ht₂' := Int.le_trans ht₂ (Int.mul_le_mul_of_nonneg_left hta hk)
  have hp₂' := Int.le_trans hp₂ (Int.mul_le_mul_of_nonneg_left hpa hkk)
  have haₗ := Int.add_le_add ht₁ hm.1.1
  have haᵤ := Int.add_le_add ht₂' hm.1.2
  have hbₗ := Int.add_le_add hp₁ hm.2.1
  have hbᵤ := Int.add_le_add hp₂' hm.2.2
  dsimp only
  change (-_ ≤ _ ∧ _ ≤ _) ∧ (-_ ≤ _ ∧ _ ≤ _)
  have hmatchA : (k:Int)*(4*(G.tau:Int)-sum₂ (List.finRange n) (cell b)) +
        ((k:Int)*sum₂ (List.finRange n) (cell b) - (n:Int)*n) = 4*(k:Int)*G.tau - (n:Int)^2 := by grind
  let H := sum (List.finRange n) (fun x => size (List.finRange n) b (b x) * size (List.finRange n) b (b x))
  have hmatchB : ((k:Int)*k)*(16*(G.paths:Int)-H) + (((k:Int)*k)*H-(n:Int)*n*n) =
      16*((k:Int)*k)*G.paths - (n:Int)^3 := by grind
  change _ ≤ _ + (((k:Int)*k)*H-(n:Int)*n*n) at hbₗ
  change _ + (((k:Int)*k)*H-(n:Int)*n*n) ≤ _ at hbᵤ
  rw [hmatchA] at haₗ haᵤ
  rw [hmatchB] at hbₗ hbᵤ
  simp only [Int.mul_neg] at haₗ hbₗ
  dsimp [E] at haₗ haᵤ hbₗ hbᵤ
  omega

/-- Property Q_k gives the two normalized limits on the original finite
graphs, with leading constants 1/(4k) and 1/(16k²). -/
theorem propertyQ_densities (G : (n : Nat) → Graph n) (k : Nat) (h : PropertyQ G k) :
    Small 2 (fun n => 4*(k:Int)*(G n).tau - (n:Int)^2) ∧
      Small 3 (fun n => 16*((k:Int)*k)*(G n).paths - (n:Int)^3) := by
  obtain ⟨b, d, e, hd, he, N, hN⟩ := h
  let E := fun n => (k:Int)*((k:Int)*(e n : Int))
  have hE : Small 2 E := (he.scale k).scale k
  have hn : Small 2 (fun n : Nat => (n : Int)) := by simpa using small_one.raise
  have ht := ((hE.scale 9).add (hn.scale 2)).scale k
  have ha := ht.add hd.raise
  have hT := ha.dominate N (f := fun n => 4*(k:Int)*(G n).tau - (n:Int)^2)
    (fun n hn => (finite_balanced_bounds (G n) (b n) (d n) (e n) (hN n hn).1 (hN n hn).2).1)
  have hp := ((hE.raise.scale 12).add (hn.raise.scale 8)).scale (k*k)
  have dh := ((hd.raise.scale (k+1)).raise)
  have hb := hp.add dh
  refine ⟨hT, hb.dominate N ?_⟩
  intro n hn
  have h := (finite_balanced_bounds (G n) (b n) (d n) (e n) (hN n hn).1 (hN n hn).2).2
  simpa only [E, Int.natCast_add, Int.natCast_mul, Int.natCast_one, show (((12:Nat):Int)) = 12 by decide, show (((8:Nat):Int)) = 8 by decide, Int.mul_assoc] using h

/-- Given two density estimates at precision 6r+2, bound the relative
difference between the squared pair density and the triple density. -/
private theorem ratio_from_bounds (r X A B : Int) (hr : 0 ≤ r) (hX : 0 ≤ X)
    (hA : -X ≤ (6*r+2)*(A-X))
    (hB : -(X*X) ≤ (6*r+2)*(B-X*X) ∧ (6*r+2)*(B-X*X) ≤ X*X) :
    r*(B-A*A) ≤ B := by
  let s := 6*r+2
  have hs : 0 < s := by dsimp [s]; omega
  have hxx := Int.mul_nonneg hX hX
  have hlin := Int.mul_le_mul_of_nonneg_right hA hX
  have hsq : 0 ≤ (A-X)*(A-X) := by
    by_cases h : 0 ≤ A-X
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hsquare := Int.mul_nonneg (Int.le_of_lt hs) hsq
  have htwo : s*(X*X-A*A) ≤ 2*(X*X) := by
    have hform : s*(X*X-A*A) = -2*((s*(A-X))*X) - s*((A-X)*(A-X)) := by grind
    change -X*X ≤ (s*(A-X))*X at hlin
    rw [Int.neg_mul] at hlin
    rw [hform]
    omega
  have hthree : s*(B-A*A) ≤ 3*(X*X) := by
    have hz : s*(B-A*A) = s*(B-X*X) + s*(X*X-A*A) := by grind
    change -(X*X) ≤ s*(B-X*X) ∧ s*(B-X*X) ≤ X*X at hB
    rw [hz]; omega
  have hscaled := Int.mul_le_mul_of_nonneg_left hthree hr
  have hB' : s*B ≥ (s-1)*(X*X) := by
    have hl := hB.1
    change _ ≤ s*(B-X*X) at hl
    simp only [Int.mul_sub, Int.sub_mul, Int.one_mul] at hl ⊢
    omega
  have hr' : 3*r ≤ s-1 := by dsimp [s]; omega
  have hm := Int.mul_le_mul_of_nonneg_right hr' hxx
  have eq₁ : r*(s*(B-A*A)) = s*(r*(B-A*A)) := by grind
  have eq₂ : r*(3*(X*X)) = (3*r)*(X*X) := by grind
  rw [eq₁, eq₂] at hscaled
  exact Int.le_of_mul_le_mul_left (Int.le_trans hscaled (Int.le_trans hm hB')) hs

/-- This statement uses the paper's multiplicative normalization. Its right
side is nP itself. No division is needed at small n or when P = 0. -/
def RelativelySharp (G : (n : Nat) → Graph n) : Prop :=
  ∀ r : Nat, ∃ N : Nat, ∀ n ≥ N,
    r * (n*(G n).paths - (G n).tau^2) ≤ n*(G n).paths

theorem propertyQ_sharp (G : (n : Nat) → Graph n) (k : Nat) (hk : 0 < k) (h : PropertyQ G k) :
    RelativelySharp G := by
  obtain ⟨hτ, hp⟩ := propertyQ_densities G k h
  intro r
  obtain ⟨N, hN⟩ := hτ (6*r+2)
  obtain ⟨M, hM⟩ := hp.raise (6*r+2)
  refine ⟨max N M, fun n hn => ?_⟩
  have ha := hN n (by omega)
  have hb := hM n (by omega)
  let X := (n:Int)^2
  let A := 4*(k:Int)*(G n).tau
  let C := 16*((k:Int)*k)
  let B := C*((n:Int)*(G n).paths)
  have hx : 0 ≤ X := by
    change 0 ≤ (n:Int)^2
    have := Int.mul_nonneg (a := (n:Int)) (b := (n:Int)) (by omega) (by omega)
    simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using this
  have hh : X*X = (n:Int)^4 := by unfold X; grind
  have he : (n:Int)*(16*((k:Int)*k)*(G n).paths-(n:Int)^3) = B-X*X := by dsimp [B,C,X]; grind
  simp only [Int.natCast_add, Int.natCast_mul] at ha hb
  change _ ≤ (6*(r:Int)+2)*((n:Int)*(16*((k:Int)*k)*(G n).paths-(n:Int)^3)) ∧
    (6*(r:Int)+2)*((n:Int)*(16*((k:Int)*k)*(G n).paths-(n:Int)^3)) ≤ _ at hb
  rw [he, ← hh] at hb
  have hratio := ratio_from_bounds (r:Int) X A B (by omega) hx ha.1 hb
  have hleft : (r:Int)*(B-A*A) = C*((r:Int)*((n:Int)*(G n).paths-((G n).tau:Int)^2)) := by
    dsimp [B,A,C]; grind
  rw [hleft] at hratio
  have hc : 0 < C := Int.mul_pos (by decide) (Int.mul_pos (by omega) (by omega))
  have hle := Int.le_of_mul_le_mul_left hratio hc
  have ht := (G n).tau_bound
  have hfinal : ((r * (n*(G n).paths - (G n).tau^2) : Nat) : Int) ≤ ((n*(G n).paths : Nat) : Int) := by
    simpa only [Int.natCast_mul, Int.ofNat_sub ht, Int.natCast_pow] using hle
  omega

end Clustered.Cut
