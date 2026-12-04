import Std

/-! The pointwise identity in the graphon proof and uniqueness of the four
weights in the closing remark. All algebra is valid over a commutative ring.
The block labels describe the partition of the three sampled vertices. -/
namespace Clustered.Triple
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The expected pair error conditional on the two block labels. -/
def err (i j : Nat) (p : R) : R := if i = j then 1-p else p

/-- Weighted probability that the pair with labels j,k changes its
same-block status under the four moves at the sampled vertex labelled i.
Here p,q are the edge probabilities from the pivot to the two endpoints. -/
def moved (w₁ w₂ w₃ w₄ : R) (i j k : Nat) (p q : R) : R :=
  if i = j then
    if i = k then w₄*(1-p*q) else w₂*q
  else if i = k then w₂*p
  else if j = k then (w₁+w₂+w₃)*(p+q-2*p*q)
  else (w₁+w₂)*p*q

def contribution (w₁ w₂ w₃ w₄ : R) (i j k : Nat) (p q r : R) : R :=
  moved w₁ w₂ w₃ w₄ i j k p q * (1-2*err j k r) +
  moved w₁ w₂ w₃ w₄ j i k p r * (1-2*err i k q) +
  moved w₁ w₂ w₃ w₄ k i j q r * (1-2*err i j p)

def target (i j k : Nat) (p q r : R) : R :=
  4*(p*q*(1-r)+p*r*(1-q)+q*r*(1-p)) -
  2*(err i j p*err i k q + err i j p*err j k r + err i k q*err j k r)

/-- The manuscript's pointwise formula M = 4p − 2ω holds identically in
all three edge probabilities, in each of the five possible partitions. -/
theorem pointwise (i j k : Nat) (p q r : R) :
    contribution 1 1 1 2 i j k p q r = target i j k p q r := by
  by_cases a : i = j <;> by_cases b : i = k <;> by_cases c : j = k <;>
    simp_all [contribution, moved, err, target] <;> grind only

/-- The four tests in the paper already determine the coefficients over
every characteristic-zero field. At the binary edge probabilities these
are the four graph configurations of the closing remark. -/
theorem weights_unique {F : Type} [Field F] [IsCharP F 0] (a b c d : F)
    (h : ∀ (i j k : Nat) (p q r : Bool),
      contribution a b c d i j k (if p then 1 else 0) (if q then 1 else 0) (if r then 1 else 0) =
      target i j k (if p then 1 else 0) (if q then 1 else 0) (if r then 1 else 0)) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 2 := by
  have h₁ := h 0 0 0 false false false
  have h₂ := h 0 1 2 true true false
  have h₃ := h 0 0 1 false true false
  have h₄ := h 0 0 1 true true false
  simp only [contribution, moved, target, err, if_true] at h₁ h₂ h₃ h₄
  grind

/-- The cubic perturbation in the final discussion. It preserves the
first two moments and has the asserted change in the third moment. -/
theorem perturbation (a b e t : R) (h : t^2 = 2*(a-b)*e - 3*e^2) :
    (a-2*e)+(b+e+t)+(b+e-t) = a+2*b ∧
    (a-2*e)^2+(b+e+t)^2+(b+e-t)^2 = a^2+2*b^2 ∧
    (a-2*e)^3+(b+e+t)^3+(b+e-t)^3-a^3-2*b^3 = -6*e*(a-b-2*e)^2 := by
  grind

end Clustered.Triple
