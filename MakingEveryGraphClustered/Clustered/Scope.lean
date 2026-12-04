import Clustered.Converse

/-! Integer formulations of convergence and of the forward implication for arbitrary
graph sequences. The proof is `ClusterAnalysis.structure_necessity`, and the
real-limit equivalence is `ClusterAnalysis.finite_structure_iff`. -/
namespace Clustered.Cut

/-- Cauchy criterion for τ(Gₙ)/n², with denominators cleared. -/
def DensityConverges (G : (n : Nat) → Graph n) : Prop :=
  ∀ r : Nat, ∃ N : Nat, ∀ n ≥ N, ∀ m ≥ N,
    r * ((G n).tau * m^2) ≤ r * ((G m).tau * n^2) + n^2*m^2

/-- The limiting edit density is strictly positive if the normalized density
converges and is eventually bounded below by a positive reciprocal. -/
def PositiveDensity (G : (n : Nat) → Graph n) : Prop :=
  ∃ s : Nat, 0 < s ∧ ∃ N : Nat, ∀ n ≥ N, n^2 ≤ s * (G n).tau

/-- The necessity direction of Theorem 1.3 in integer form. See
`ClusterAnalysis.structure_necessity` for its proof. Symmetry in n,m in
`DensityConverges` supplies the opposite bound. -/
def StructureNecessity : Prop :=
  ∀ G : (n : Nat) → Graph n,
    DensityConverges G → PositiveDensity G → RelativelySharp G →
    ∃ k : Nat, 0 < k ∧ PropertyQ G k

end Clustered.Cut
