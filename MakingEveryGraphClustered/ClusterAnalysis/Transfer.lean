import ClusterAnalysis.FiniteIntegral
import ClusterAnalysis.RoundingError

open MeasureTheory Set
open scoped BigOperators
noncomputable section

namespace ClusterAnalysis.Transfer

/-- A rectangle estimate on any common probability space gives a single
partition of the original vertices, with explicit balance and cut errors. -/
theorem round_common_space {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n k : ℕ} (hk : 0 < k) (v : Ω → Fin n) (hv : Measurable v)
    (hvMass : ∀ a, μ.real (v ⁻¹' {a}) = (n:ℝ)⁻¹)
    (c : Ω → Fin k) (hc : Measurable c) (hcMass : ∀ i, μ.real (c ⁻¹' {i}) = (k:ℝ)⁻¹)
    (G : Fin n → Fin n → ℝ) (e : ℝ)
    (hcut : ∀ (s t : Set Ω), MeasurableSet s → MeasurableSet t →
       |∫ z in s ×ˢ t, G (v z.1) (v z.2) - half (c z.1) (c z.2) ∂μ.prod μ| ≤ e) :
    ∃ b : Fin n → Fin k,
      (∀ i, |(n:ℝ)⁻¹ * ((Finset.univ.filter fun a => b a=i).card:ℝ) - (k:ℝ)⁻¹| ≤ 4*(k:ℝ)^2*e) ∧
      (∀ s t : Finset (Fin n),
         |((n:ℝ)⁻¹)^2 * ∑ a ∈ s, ∑ d ∈ t, (G a d-half (b a) (b d))| ≤ (1+4*(k:ℝ)^2)*e) := by
  classical
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let A := Fin n × Fin k
  let P : Ω → A := fun x => (v x,c x)
  have hP : Measurable P := hv.prodMk hc
  let w : A → ℝ := fun a => μ.real (P ⁻¹' {a})
  have hw (a : A) : 0 ≤ w a := measureReal_nonneg
  have hm : ∑ a, w a = 1 := by simpa [w] using (fiber_mass (μ:=μ) P hP Finset.univ).symm
  have hcell (i : Fin k) : ∑ a : A, (if a.2=i then w a else 0) = (k:ℝ)⁻¹ := by
    let s := Finset.univ.filter (fun a : A => a.2=i)
    have he : P ⁻¹' (s:Set A) = c ⁻¹' {i} := by ext x; simp [s,P]
    have h := fiber_mass (μ:=μ) P hP s
    rw [he,hcMass] at h
    simpa [s,Finset.sum_filter,w] using h.symm
  have hrect (s t : Finset A) : |rect w (fun x y => G x.1 y.1-half x.2 y.2) s t| ≤ e := by
    have h := fiber_rect (μ:=μ) P hP (fun a d : A => G a.1 d.1-half a.2 d.2) s t
    change _ = rect w _ s t at h
    rw [←h]
    exact hcut _ _ (hP s.measurableSet) (hP t.measurableSet)
  obtain ⟨b,hbad⟩ := round_weights w hw Prod.fst Prod.snd G (k:ℝ)⁻¹ e hcell hrect
  let L := badWeight w Prod.snd (fun a : A => b a.1)
  change ((k:ℝ)⁻¹ / 2)*L ≤ (Fintype.card (Fin k):ℝ)*(2*e) at hbad
  simp only [Fintype.card_fin] at hbad
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hL : L ≤ 4*(k:ℝ)^2*e := by
    have h := mul_le_mul_of_nonneg_left hbad (show 0 ≤ 2*(k:ℝ) by positivity)
    calc
      L = (2*k)*((k:ℝ)⁻¹/2*L) := by field_simp
      _ ≤ _ := h
      _ = _ := by ring
  refine ⟨b,?_,?_⟩
  · intro i
    have mass (f : Fin n → ℝ) : (∑ a : A, w a * f a.1) = (n:ℝ)⁻¹ * ∑ x, f x :=
      (integrate_fibers (μ:=μ) P hP (fun a => f a.1)).symm.trans (uniform_integral v hv hvMass f)
    have h1 := mass (fun x => if b x=i then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_boole] at h1
    have h2 := relabel_mass w hw Prod.snd (fun a : A => b a.1) i
    rw [h1,hcell] at h2
    exact h2.trans hL
  · intro s t
    let lift (u : Finset (Fin n)) := Finset.univ.filter fun a : A => a.1 ∈ u
    have hpre (u : Finset (Fin n)) : P ⁻¹' (lift u:Set A) = v ⁻¹' (u:Set (Fin n)) := by ext x; simp [lift,P]
    let D := fun x y => G x y-half (b x) (b y)
    have h1 := fiber_rect (μ:=μ) P hP (fun a z : A => D a.1 z.1) (lift s) (lift t)
    rw [hpre,hpre] at h1
    have h2 := uniform_rect v hv hvMass D s t
    have h3 := relabel_close w hw hm Prod.snd (fun a : A => b a.1) (fun a z : A => G a.1 z.1) e hrect (lift s) (lift t)
    change |rect w (fun a z : A => D a.1 z.1) (lift s) (lift t)| ≤ e+L at h3
    change _ = rect w (fun a z : A => D a.1 z.1) (lift s) (lift t) at h1
    rw [←h1] at h3
    change |∫ z in (v ⁻¹' (s:Set (Fin n))) ×ˢ (v ⁻¹' (t:Set (Fin n))), D (v z.1) (v z.2) ∂μ.prod μ| ≤ _ at h3
    rw [h2] at h3
    apply h3.trans
    linarith
end ClusterAnalysis.Transfer
