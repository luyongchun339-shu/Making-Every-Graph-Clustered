import ClusterAnalysis.FiniteIntegral
import ClusterAnalysis.RigidityModel
import Clustered.StepBridge
open MeasureTheory Set Filter
open scoped BigOperators unitInterval ENNReal
noncomputable section
namespace ClusterAnalysis
open Clustered

def adjacency (G : Clustered.Graph n) (p : Fin n × Fin n) : ℝ := if G.edge p.1 p.2 then 1 else 0
theorem adjacency_unit (G : Graph n) (p : Fin n × Fin n) : adjacency G p ∈ Icc 0 1 := by
  unfold adjacency; split <;> norm_num
theorem adjacency_symm (G : Graph n) (x y : Fin n) : adjacency G (x,y)=adjacency G (y,x) := by
  simp [adjacency,G.symm x y]

def vertexMeasure (n : ℕ) [NeZero n] : Measure (Fin n) := (volume : Measure I).map (canonicalLabel n)
instance (n : ℕ) [NeZero n] : IsProbabilityMeasure (vertexMeasure n) :=
  Measure.isProbabilityMeasure_map (measurable_canonicalLabel n).aemeasurable

theorem vertexMP (n : ℕ) [NeZero n] : MeasurePreserving (canonicalLabel n) volume (vertexMeasure n) :=
  ⟨measurable_canonicalLabel n,rfl⟩

def graphStep [NeZero n] (G : Graph n) : GraphonI :=
  bundle volume (adjacency G ∘ Prod.map (canonicalLabel n) (canonicalLabel n))
    ((Measurable.of_discrete (f := adjacency G)).comp ((measurable_canonicalLabel n).prodMap (measurable_canonicalLabel n)))
    (fun _ _ => adjacency_symm G _ _) (fun _ => adjacency_unit G _)

theorem graphStep_ae [NeZero n] (G : Graph n) :
    (graphStep G).toAEEqFun =ᵐ[(volume : Measure I).prod volume]
      (adjacency G ∘ Prod.map (canonicalLabel n) (canonicalLabel n)) := bundle_ae _ _ _ _

theorem graphStep_tau [NeZero n] (G : Graph n) :
    graphonTau (graphStep G) = tau (vertexMeasure n) (adjacency G) :=
  (tau_congr_kernel (graphStep_ae G)).trans (tau_pullback (vertexMP n) _ (Measurable.of_discrete ..))

theorem vertex_average [NeZero n] (f : Fin n → ℝ) :
    (∫ x, f x ∂vertexMeasure n) = (n:ℝ)⁻¹ * ∑ x, f x := by
  rw [vertexMeasure,integral_map (measurable_canonicalLabel n).aemeasurable
    (Measurable.of_discrete (f := f)).aestronglyMeasurable]
  exact Transfer.uniform_integral _ (measurable_canonicalLabel n) (by simpa only [one_div] using canonicalLabel_mass n) f

theorem finSum_eq [DecidableEq γ] (xs : List γ) (h : xs.Nodup) (f : γ → ℤ) :
    Clustered.sum xs f = ∑ x ∈ xs.toFinset, f x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    simp [ih h.2,h.1]

theorem list_sum_real (f : Fin n → ℤ) :
    ((Clustered.sum (List.finRange n) f : ℤ) : ℝ) = ∑ i, (f i : ℝ) := by
  simp [finSum_eq _ (List.nodup_finRange _) f]

theorem ordered_cost_real (G : Graph n) (b : Fin n → ℕ) :
    2*(G.cost b : ℝ) = ∑ x, ∑ y, ((Clustered.pairError G.edge b x y : ℤ) : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (G.ordered_cost b)
  push_cast at h
  simpa only [list_sum_real] using h.symm

theorem graphStep_q [NeZero n] (G : Graph n) :
    graphonQ (graphStep G) = ((G.paths:ℝ)+(G.edges:ℝ))/(n:ℝ)^3 := by
  rw [graphonQ,q_congr_kernel (graphStep_ae G),q_pullback (vertexMP n) _ (Measurable.of_discrete ..)]
  unfold q
  simp_rw [vertex_average]
  let F (x y z : Fin n) := (Clustered.Cut.graphLayers G).val x y *
      (Clustered.Cut.graphLayers G).val x z * (Clustered.Cut.graphLayers G).compl.val y z
  have hf (x y z : Fin n) : (F x y z : ℝ) =
      8*(adjacency G (x,y)*adjacency G (x,z)*(1-adjacency G (y,z))) := by
    simp only [F,Clustered.Cut.Layers.compl_val,Clustered.Cut.graph_val,adjacency]
    cases G.edge x y <;> cases G.edge x z <;> cases G.edge y z <;> norm_num [Clustered.Cut.bit]
  have h := congrArg (Int.cast : ℤ → ℝ) (Clustered.StepBridge.path_step G)
  change ((Clustered.sum (List.finRange n) (fun x => Clustered.sum (List.finRange n)
    (fun y => Clustered.sum (List.finRange n) (F x y))) : ℤ) : ℝ) = _ at h
  simp only [list_sum_real,hf, ← Finset.mul_sum] at h
  push_cast at h
  simp_rw [← Finset.mul_sum]
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp
  linarith

end ClusterAnalysis
