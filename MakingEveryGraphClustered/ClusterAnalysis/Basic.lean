import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real

open MeasureTheory Filter
open scoped BigOperators ENNReal
noncomputable section

namespace ClusterAnalysis

variable {α : Type*} [MeasurableSpace α]

/-- A countable fractional cluster partition. Mass left over is dust. -/
structure FractionalPartition (α : Type*) [MeasurableSpace α] (μ : Measure α) where
  f : ℕ → α → ℝ
  meas : ∀ i, Measurable (f i)
  nonneg : ∀ i, ∀ᵐ x ∂μ, 0 ≤ f i x
  sum_le : ∀ N, ∀ᵐ x ∂μ, ∑ i ∈ Finset.range N, f i x ≤ 1

def quad (μ : Measure α) (W : α × α → ℝ) (g : α → ℝ) : ℝ :=
  ∫ p, (1 - 2 * W p) * g p.1 * g p.2 ∂(μ.prod μ)

def cost (μ : Measure α) (W : α × α → ℝ) (f : FractionalPartition α μ) : ℝ :=
  (∫ p, W p ∂(μ.prod μ)) / 2 + (∑' i, quad μ W (f.f i)) / 2

def tau (μ : Measure α) (W : α × α → ℝ) : ℝ :=
  sInf (Set.range (cost μ W))

def degree (μ : Measure α) (W : α × α → ℝ) (x : α) : ℝ := ∫ y, W (x,y) ∂μ

def codegree (μ : Measure α) (W : α × α → ℝ) (x y : α) : ℝ :=
  ∫ z, W (x,z) * W (y,z) ∂μ

def q (μ : Measure α) (W : α × α → ℝ) : ℝ :=
  (∫ x, ∫ y, ∫ z, W (x,y) * W (x,z) * (1 - W (y,z)) ∂μ ∂μ ∂μ) / 2

def dust (μ : Measure α) : FractionalPartition α μ where
  f := fun _ _ => 0
  meas := fun _ => measurable_const
  nonneg := by simp
  sum_le := by simp

@[simp] theorem cost_dust (μ : Measure α) (W : α × α → ℝ) :
    cost μ W (dust μ) = (∫ p, W p ∂(μ.prod μ)) / 2 := by
  simp [cost, quad, dust]

end ClusterAnalysis
