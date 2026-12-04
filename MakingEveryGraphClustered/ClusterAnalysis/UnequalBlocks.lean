import ClusterAnalysis.RigidityModel

open MeasureTheory Set Filter
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- The block masses are the full distribution of the finite-valued label. -/
theorem integral_by_labels {k : ℕ} (c : α → Fin k) (hc : Measurable c) (g : Fin k → ℝ) :
    (∫ x,g (c x) ∂μ) = ∑ i, μ.real (c ⁻¹' {i}) * g i := by
  classical
  let B (i : Fin k) := c ⁻¹' {i}
  let F (i : Fin k) := (B i).indicator (fun _ => g i)
  have hme (i : Fin k) : MeasurableSet (B i) := hc (measurableSet_singleton i)
  have hint (i) : Integrable (F i) μ := (integrable_const (g i)).indicator (hme i)
  have hsum (x : α) : g (c x) = ∑ i, F i x := by
    simp [F,B,Set.indicator,eq_comm (a := c x)]
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  simp only [F, integral_indicator_const _ (hme _),smul_eq_mul,B]

/-- A disjoint union of half-density blocks of arbitrary masses has cluster
distance one quarter of their squared-mass sum and induced path density one
sixteenth of their cubed-mass sum. Null fibers are allowed. -/
theorem unequal_block_values {k : ℕ} (c : α → Fin k) (hc : Measurable c) :
    tau μ (balancedKernel c) = (∑ i, (μ.real (c ⁻¹' {i}))^2)/4 ∧
    q μ (balancedKernel c) = (∑ i, (μ.real (c ⁻¹' {i}))^3)/16 := by
  classical
  let M (i : Fin k) := μ.real (c ⁻¹' {i})
  let W := balancedKernel c
  have hW := BddMeas.ofUnit (measurable_balancedKernel hc) (balancedKernel_unit c)
  have hint (i : Fin k) (a : ℝ) : (∫ x,(if c x=i then a else 0) ∂μ)=M i*a := by
    let B := c ⁻¹' {i}
    have he : (fun x => if c x=i then a else 0) = B.indicator (fun _ => a) := by
      funext x; by_cases h : c x=i <;> simp [B,Set.indicator,h]
    rw [he,integral_indicator_const _ (hc (measurableSet_singleton i)),smul_eq_mul]
  have hlaw (x) : (∫ y, W (x,y) ∂μ) = M (c x)*(1/2) := by
    simpa only [W,balancedKernel,eq_comm (a := c x)] using hint (c x) (1/2)
  have hInt : (∫ p,W p ∂μ.prod μ) = (∑ i, (M i)^2)/2 := by
    rw [integral_prod W (hW.integrable _)]
    simp only [hlaw]
    rw [integral_by_labels (μ := μ) c hc (fun i => M i*(1/2)),Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [M]; ring
  constructor
  · have hle : (∫ p,W p ∂μ.prod μ)/2 ≤ tau μ W := by
      letI : Nonempty (FractionalPartition α μ) := ⟨dust μ⟩
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨f,rfl⟩
      have hq (i) : 0 ≤ quad μ W (f.f i) := by
        apply integral_nonneg_of_ae
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (f.nonneg i),
          Measure.quasiMeasurePreserving_snd.ae (f.nonneg i)] with p hx hy
        have h : 0 ≤ 1-2*W p := by unfold W balancedKernel; split <;> norm_num
        exact mul_nonneg (mul_nonneg h hx) hy
      exact le_add_of_nonneg_right (div_nonneg (tsum_nonneg hq) (by norm_num))
    have hge := tau_le_cost (μ := μ) W (.of_forall (balancedKernel_unit c)) (dust μ)
    rw [cost_dust] at hge
    change tau μ W = (∑ i,(M i)^2)/4
    rw [le_antisymm hge hle,hInt]; ring
  · have he (x y z : α) : W (x,y)*W (x,z)*(1-W (y,z)) =
        if c y=c x then (if c z=c x then 1/8 else 0) else 0 := by
      by_cases h₁ : c y=c x <;> by_cases h₂ : c z=c x <;> by_cases h₃ : c y=c z <;>
        (simp_all [W,balancedKernel,eq_comm] <;> norm_num)
    have hinner (x y : α) : (∫ z,W (x,y)*W (x,z)*(1-W (y,z)) ∂μ) =
        if c y=c x then M (c x)*(1/8) else 0 := by
      simp only [he]
      split <;> simp_all
    change q μ W = (∑ i,(M i)^3)/16
    simp only [q,hinner,hint]
    rw [integral_by_labels (μ := μ) c hc (fun i => M i*(M i*(1/8)))]
    rw [Finset.sum_div,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [M]; ring

end ClusterAnalysis
