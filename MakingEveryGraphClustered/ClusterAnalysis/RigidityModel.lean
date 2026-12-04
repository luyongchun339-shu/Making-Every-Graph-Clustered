import ClusterAnalysis.Rigidity
import ClusterAnalysis.Graphons

open MeasureTheory Filter Set
noncomputable section
namespace ClusterAnalysis
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α) [IsProbabilityMeasure μ]

def balancedKernel {k : ℕ} (c : α → Fin k) (p : α × α) : ℝ :=
  if c p.1 = c p.2 then 1/2 else 0

theorem measurable_balancedKernel {k : ℕ} {c : α → Fin k} (hc : Measurable c) : Measurable (balancedKernel c) :=
  Measurable.ite (measurableSet_eq_fun (hc.comp measurable_fst) (hc.comp measurable_snd))
    measurable_const measurable_const

omit [MeasurableSpace α] in
theorem balancedKernel_unit {k : ℕ} (c : α → Fin k) (p : α×α) : balancedKernel c p ∈ Icc 0 1 := by
  unfold balancedKernel
  split <;> constructor <;> norm_num

omit [MeasurableSpace α] in
theorem balancedKernel_symm {k : ℕ} (c : α → Fin k) (x y : α) : balancedKernel c (x,y)=balancedKernel c (y,x) := by
  simp [balancedKernel,eq_comm]

/-- The equal-block kernel has exactly the two extremal densities. -/
theorem equal_block_values {k : ℕ} (hk : 0<k) (c : α → Fin k) (hc : Measurable c)
    (hm : ∀ i, μ.real (c ⁻¹' {i}) = 1/(k:ℝ)) :
    tau μ (balancedKernel c) = 1/(4*(k:ℝ)) ∧ q μ (balancedKernel c) = 1/(16*(k:ℝ)^2) := by
  classical
  letI : Nonempty (FractionalPartition α μ) := ⟨dust μ⟩
  let B := fun i : Fin k => c ⁻¹' {i}
  have hB (i : Fin k) : MeasurableSet (B i) := hc (measurableSet_singleton i)
  have hint (a : ℝ) (i : Fin k) : (∫ x, (if c x=i then a else 0) ∂μ)=a/(k:ℝ) := by
    have he : (fun x => if c x = i then a else 0) = (B i).indicator (fun _ => a) := by
      funext x
      by_cases h : c x=i <;> simp [B,Set.indicator,h]
    rw [he,integral_indicator_const _ (hB i),smul_eq_mul,hm]
    ring
  have law (x : α) : (∫ y, balancedKernel c (x,y) ∂μ)=(1/2)/(k:ℝ) := by
    simpa only [balancedKernel,eq_comm (a := c x)] using hint (1/2) (c x)
  have fbound := BddMeas.ofUnit (measurable_balancedKernel hc) (balancedKernel_unit c)
  have he : (∫ p, balancedKernel c p ∂μ.prod μ)=(1/2)/(k:ℝ) := by
    rw [integral_prod _ (fbound.integrable _)]
    simp only [law,integral_const,probReal_univ,one_smul]
  constructor
  · have hl : (∫ p, balancedKernel c p ∂μ.prod μ)/2 ≤ tau μ (balancedKernel c) := by
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨f,rfl⟩
      have hq (i : ℕ) : 0 ≤ quad μ (balancedKernel c) (f.f i) := by
        apply integral_nonneg_of_ae
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (f.nonneg i),
          Measure.quasiMeasurePreserving_snd.ae (f.nonneg i)] with p hx hy
        have hh : 0 ≤ 1-2*balancedKernel c p := by unfold balancedKernel; split <;> norm_num
        exact mul_nonneg (mul_nonneg hh hx) hy
      have hp : 0 ≤ ∑' i, quad μ (balancedKernel c) (f.f i) := tsum_nonneg hq
      unfold cost
      linarith
    have hu := tau_le_cost (balancedKernel c) (.of_forall (balancedKernel_unit c)) (dust μ)
    rw [cost_dust] at hu
    rw [le_antisymm hu hl,he]
    ring
  · have he (x y z : α) :
        balancedKernel c (x,y)*balancedKernel c (x,z)*(1-balancedKernel c (y,z)) =
        if c y=c x then (if c z=c x then 1/8 else 0) else 0 := by
      by_cases h₁ : c y=c x <;> by_cases h₂ : c z=c x <;> by_cases h₃ : c y=c z <;>
        (simp_all [balancedKernel,eq_comm] <;> norm_num)
    have hinner (x y : α) : (∫ z,
        balancedKernel c (x,y)*balancedKernel c (x,z)*(1-balancedKernel c (y,z)) ∂μ) =
        if c y=c x then (1/8)/(k:ℝ) else 0 := by
      simp only [he]
      split <;> simp_all
    simp only [q,hinner,hint,integral_const,probReal_univ,one_smul]
    have hk' : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp
    ring

open scoped unitInterval

/-- The canonical equal-interval labeling, with the right endpoint assigned to the final cell. -/
abbrev canonicalLabel (k : ℕ) [NeZero k] : I → Fin k := Graphon.toVertex k

theorem measurable_canonicalLabel (k : ℕ) [NeZero k] : Measurable (canonicalLabel k) :=
  Graphon.measurable_toVertex

theorem canonicalLabel_mass (k : ℕ) [NeZero k] (i : Fin k) :
    volume.real (canonicalLabel k ⁻¹' {i}) = 1/(k:ℝ) := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hi : (i:ℝ) + 1 ≤ (k:ℝ) := by exact_mod_cast i.isLt
  let a : I := ⟨(i:ℝ)/k, div_nonneg (by positivity) hk.le,
    (div_le_one hk).mpr (by linarith)⟩
  let b : I := ⟨((i:ℝ)+1)/k, div_nonneg (by positivity) hk.le, (div_le_one hk).mpr hi⟩
  have hab : canonicalLabel k ⁻¹' {i} =ᵐ[volume] Ico a b := by
    filter_upwards [volume.ae_ne (1:I)] with x hx
    have hx1 : (x:ℝ) < 1 := lt_of_le_of_ne x.property.2 (fun h => hx (Subtype.ext h))
    have hn : 0 ≤ (k:ℝ) * x := mul_nonneg hk.le x.property.1
    have hl : ⌊(k:ℝ) * x⌋₊ < k := (Nat.floor_lt hn).mpr (by nlinarith)
    apply propext
    change (⟨min (k-1) ⌊(k:ℝ) * x⌋₊,_⟩ : Fin k) = i ↔ a ≤ x ∧ x < b
    rw [Fin.ext_iff]
    change min (k-1) ⌊(k:ℝ) * x⌋₊ = i.val ↔ (i:ℝ)/k ≤ x ∧ (x:ℝ) < ((i:ℝ)+1)/k
    rw [min_eq_right (by omega), Nat.floor_eq_iff hn,div_le_iff₀ hk,lt_div_iff₀ hk,mul_comm]
  rw [Measure.real, measure_congr hab,unitInterval.volume_Ico]
  change (ENNReal.ofReal (((i:ℝ)+1)/k-(i:ℝ)/k)).toReal = 1/k
  rw [show ((i:ℝ)+1)/k-(i:ℝ)/k = 1/k by ring, ENNReal.toReal_ofReal (by positivity)]

/-- The canonical balanced half-density graphon on `[0,1]`. -/
def canonicalModel (k : ℕ) [NeZero k] : GraphonI :=
  bundle volume (balancedKernel (canonicalLabel k)) (measurable_balancedKernel (measurable_canonicalLabel k))
    (balancedKernel_symm _) (balancedKernel_unit _)

theorem canonicalModel_values (k : ℕ) [NeZero k] :
    graphonTau (canonicalModel k) = 1/(4*(k:ℝ)) ∧
    graphonQ (canonicalModel k) = 1/(16*(k:ℝ)^2) := by
  have h := bundle_ae (μ := (volume : Measure I)) (balancedKernel (canonicalLabel k))
      (measurable_balancedKernel (measurable_canonicalLabel k)) (balancedKernel_symm _) (balancedKernel_unit _)
  unfold graphonTau graphonQ canonicalModel
  rw [tau_congr_kernel h,q_congr_kernel h]
  exact equal_block_values _ (NeZero.pos k) _ (measurable_canonicalLabel k) (canonicalLabel_mass k)

end ClusterAnalysis
