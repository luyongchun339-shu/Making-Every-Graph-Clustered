import ClusterAnalysis.Pullback
import Graphon.CutDistance
import Graphon.Compactness
import Graphon.Counting

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal unitInterval

noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- An everywhere bounded, everywhere symmetric measurable version of a graphon. -/
def repr (W : Graphon α μ) (p : α × α) : ℝ :=
  max 0 (min 1 ((W.toAEEqFun p + W.toAEEqFun p.swap)/2))

theorem measurable_repr (W : Graphon α μ) : Measurable (repr W) := by
  have hm := W.toAEEqFun.stronglyMeasurable.measurable
  unfold repr
  fun_prop

theorem repr_unit (W : Graphon α μ) (p : α × α) : repr W p ∈ Icc 0 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem repr_symm (W : Graphon α μ) (x y : α) : repr W (x,y) = repr W (y,x) := by
  simp [repr,add_comm]

theorem repr_ae (W : Graphon α μ) : repr W =ᵐ[μ.prod μ] W.toAEEqFun := by
  filter_upwards [W.symm', W.ae_mem_Icc] with p hs hp
  simp [repr,hs,show (W.toAEEqFun p + W.toAEEqFun p)/2 = W.toAEEqFun p by ring,
      min_eq_right hp.2,max_eq_right hp.1]

theorem cost_congr_kernel {U W : α × α → ℝ} (h : U =ᵐ[μ.prod μ] W) (f : FractionalPartition α μ) :
    cost μ U f = cost μ W f := by
  unfold cost
  rw [integral_congr_ae h]
  congr 2
  apply tsum_congr
  intro i
  apply integral_congr_ae
  filter_upwards [h] with p hp
  simp only [hp]

theorem tau_congr_kernel {U W : α × α → ℝ} (h : U =ᵐ[μ.prod μ] W) :
    tau μ U = tau μ W := by
  unfold tau
  rw [show cost μ U = cost μ W from funext (cost_congr_kernel h)]

theorem q_congr_kernel {U W : α × α → ℝ} (h : U =ᵐ[μ.prod μ] W) :
    q μ U = q μ W := by
  have hh := Measure.ae_ae_of_ae_prod h
  unfold q
  congr 1
  apply integral_congr_ae
  filter_upwards [hh] with x hx
  apply integral_congr_ae
  filter_upwards [hh,hx] with y hy hxy
  apply integral_congr_ae
  filter_upwards [hy,hx] with z hyz hxz
  simp [hxy,hxz,hyz]

/-- Bundle a concrete symmetric measurable kernel into the graphon space. -/
def bundle (μ : Measure α) [IsProbabilityMeasure μ] (W : α × α → ℝ) (hm : Measurable W)
    (hs : ∀ x y, W (x,y) = W (y,x)) (hb : ∀ p, W p ∈ Icc 0 1) : Graphon α μ where
  toAEEqFun := AEEqFun.mk W hm.aestronglyMeasurable
  symm' := by
    have h := AEEqFun.coeFn_mk (μ := μ.prod μ) W hm.aestronglyMeasurable
    filter_upwards [h,ae_prod_swap h] with p hp hps
    exact hps.trans ((hs p.2 p.1).trans hp.symm)
  ae_mem_Icc := by
    filter_upwards [AEEqFun.coeFn_mk (μ := μ.prod μ) W hm.aestronglyMeasurable] with p hp
    simpa only [hp] using hb p

theorem bundle_ae (W : α × α → ℝ) (hm hs hb) :
    (bundle μ W hm hs hb).toAEEqFun =ᵐ[μ.prod μ] W :=
  AEEqFun.coeFn_mk W hm.aestronglyMeasurable

def graphonTau (W : Graphon α μ) := tau μ W.toAEEqFun
def graphonQ (W : Graphon α μ) := q μ W.toAEEqFun

theorem graphonTau_pullback {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    (W : Graphon α μ) (φ : β → α) (hφ : MeasurePreserving φ ν μ) :
    graphonTau (Graphon.pullback W φ hφ) = graphonTau W :=
  (tau_congr_kernel (Graphon.pullback_ae W φ hφ)).trans
    (tau_pullback hφ _ W.toAEEqFun.stronglyMeasurable.measurable)

theorem graphonQ_pullback {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    (W : Graphon α μ) (φ : β → α) (hφ : MeasurePreserving φ ν μ) :
    graphonQ (Graphon.pullback W φ hφ) = graphonQ W :=
  (q_congr_kernel (Graphon.pullback_ae W φ hφ)).trans
    (q_pullback hφ _ W.toAEEqFun.stronglyMeasurable.measurable)

end ClusterAnalysis
