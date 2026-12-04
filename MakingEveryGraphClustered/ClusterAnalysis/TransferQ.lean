import Clustered.Scope
import ClusterAnalysis.TransferCut
import ClusterAnalysis.RigidityModel

open MeasureTheory Set Filter
open scoped BigOperators Topology unitInterval
noncomputable section
namespace ClusterAnalysis.Transfer
open Clustered

def adjacency (G : Graph n) (x y : Fin n) : ℝ := if G.edge x y then 1 else 0

theorem sum_fin (f : Fin n → Int) : sum (List.finRange n) f = ∑ i, f i := by
  classical
  have aux (xs : List (Fin n)) (h : xs.Nodup) : sum xs f = ∑ i ∈ xs.toFinset, f i := by
    induction xs with
    | nil => simp
    | cons a l ih =>
      have hh := List.nodup_cons.mp h
      simp [List.toFinset_cons,hh.1,ih hh.2]
  simpa using aux _ (vertices_nodup n)

private theorem size_card (b : Fin n → Fin k) (i : Fin k) :
    Cut.size (List.finRange n) b i = ((Finset.univ.filter fun a => b a = i).card : Int) := by
  simp [Cut.size,sum_fin,Cut.bit,Finset.sum_boole]

private theorem rect_cast (G : Graph n) (b : Fin n → Fin k) (s t : Fin n → Bool) :
    (Cut.rect (List.finRange n) (fun x y => 2 * Cut.bit (G.edge x y) - Cut.cell b x y) s t:ℝ) =
    2*∑ x ∈ Finset.univ.filter (fun x => s x=true), ∑ y ∈ Finset.univ.filter (fun y => t y=true),
       (adjacency G x y - half (b x) (b y)) := by
  classical
  simp only [Cut.rect,sum₂,sum_fin,Int.cast_sum,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  apply Finset.sum_congr rfl; intro x _
  by_cases hs : s x = true
  · simp only [hs,↓reduceIte,Bool.true_and]
    apply Finset.sum_congr rfl; intro y _
    cases ht : t y <;> cases ha : G.edge x y <;> by_cases hb : b x=b y <;>
      (simp [adjacency,half,Cut.bit,Cut.cell,ha,hb]; try norm_num)
  · simp [Bool.eq_false_iff.mpr hs]

private theorem block_of_close (G : Graph n) (b : Fin n → Fin k) (e : Int)
    (h : Cut.Close (List.finRange n) (fun x y => 2*Cut.bit (G.edge x y)-Cut.cell b x y) e) :
    Cut.BlockClose G b e := by
  refine ⟨fun i s t => h _ _,?_⟩
  intro i j hij
  let s := Cut.restrict b i (fun _ => true)
  let t := Cut.restrict b j (fun _ => true)
  apply le_trans _ (h s t).2
  apply le_of_eq
  apply sum_congr; intro x _
  apply sum_congr; intro y _
  by_cases hx : b x=i <;> by_cases hy : b y=j <;> simp [s,t,Cut.restrict,Cut.cell,Cut.bit,hx,hy,hij]

private def budget (p : ℕ) (C : ℝ) (e : ℕ → ℝ) (n : ℕ) := ⌈(n:ℝ)^p * (C*e n)⌉₊

private theorem small_budget (p : ℕ) (hp : 0<p) (C : ℝ) (hC : 0≤C) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (hpos : ∀ᶠ n in atTop, 0 ≤ e n) :
    Cut.Small p (fun n => (budget p C e n : Int)) := by
  intro r
  have hlim : Tendsto (fun n => (r:ℝ)*(C*e n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul he) :
       Tendsto (fun n => (r:ℝ)*(C*e n)) atTop (𝓝 ((r:ℝ)*(C*0))))
  have hh := hlim.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)
  apply eventually_atTop.mp
  filter_upwards [hh,hpos,eventually_ge_atTop (2*r+1)] with n hn hne hnlarge
  have hnr : (r:ℝ) ≤ (n:ℝ)^p/2 := by
    have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1≤n)
    have h₂ : (2:ℝ)*r+1 ≤ n := by exact_mod_cast hnlarge
    linarith [le_self_pow₀ h₁ hp.ne']
  have hc := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^p*(C*e n) by positivity)
  have hbound : (r:ℝ) * (budget p C e n:ℝ) ≤ (n:ℝ)^p := by
    have ha := mul_le_mul_of_nonneg_left hc.le (show 0 ≤ (r:ℝ) by positivity)
    have hb := mul_le_mul_of_nonneg_left hn.le (show 0 ≤ (n:ℝ)^p by positivity)
    change (r:ℝ)*(⌈(n:ℝ)^p*(C*e n)⌉₊:ℝ) ≤ _
    nlinarith
  exact ⟨by have : 0 ≤ (r:Int)*(budget p C e n:Int) := by positivity
            have : 0 ≤ (n:Int)^p := by positivity
            linarith,by exact_mod_cast hbound⟩

/-- The normalized real estimates are the three finite conditions in Q_k. -/
theorem propertyQ_of_rounded (G : (n : ℕ) → Graph n) {k : ℕ} (hk : 0<k) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0≤e n)
    (h : ∀ᶠ n in atTop, ∃ b : Fin n → Fin k, Rounded (adjacency (G n)) b (e n)) : Cut.PropertyQ G k := by
  classical
  let b := fun n => if H : ∃ b : Fin n → Fin k, Rounded (adjacency (G n)) b (e n) then H.choose else fun _ => ⟨0,hk⟩
  let C : ℝ := 4*(k:ℝ)^3
  let D : ℝ := 2*(1+4*(k:ℝ)^2)
  refine ⟨b,budget 1 C e,budget 2 D e,small_budget 1 (by decide) C (by positivity) e he hp,
    small_budget 2 (by decide) D (by positivity) e he hp,?_⟩
  apply eventually_atTop.mp
  filter_upwards [h,eventually_ge_atTop 1] with n hn hnpos
  have hround : Rounded (adjacency (G n)) (b n) (e n) := by simpa [b,hn] using hn.choose_spec
  have hnR : (0:ℝ)<n := by exact_mod_cast hnpos
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  constructor
  · intro i
    have hb := mul_le_mul_of_nonneg_left (hround.1 i) (show 0 ≤ (n:ℝ)*k by positivity)
    have hid (z : ℝ) : (n:ℝ)*k*|((n:ℝ)⁻¹*z)-(k:ℝ)⁻¹| = |(k:ℝ)*z - n| := by
      rw [←abs_of_nonneg (show 0 ≤ (n:ℝ)*k by positivity),←abs_mul]
      congr 1
      field_simp
    rw [hid] at hb
    have hbud := Nat.le_ceil ((n:ℝ)^1*(C*e n))
    have hfinal : |(k:ℝ)*((Finset.univ.filter fun a => b n a=i).card:ℝ)-n| ≤ (budget 1 C e n:ℝ) := by
      change _ ≤ (⌈_⌉₊:ℝ)
      dsimp [C] at hbud
      linarith [show (n:ℝ)*k*(4*(k:ℝ)^2*e n) = (n:ℝ)^1*(4*(k:ℝ)^3*e n) by ring]
    rw [size_card]
    have h' := abs_le.mp hfinal
    exact_mod_cast h'
  · apply block_of_close
    intro s t
    have hb := hround.2 (Finset.univ.filter fun x => s x=true) (Finset.univ.filter fun y => t y=true)
    have hid (z : ℝ) : 2*(n:ℝ)^2*|((n:ℝ)⁻¹)^2*z| = |2*z| := by
      rw [←abs_of_nonneg (show 0 ≤ 2*(n:ℝ)^2 by positivity),←abs_mul]
      congr 1
      field_simp
    have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(n:ℝ)^2 by positivity)
    rw [hid,←rect_cast] at hh
    have hfin : |(Cut.rect (List.finRange n) (fun x y => 2*Cut.bit ((G n).edge x y)-Cut.cell (b n) x y) s t:ℝ)| ≤ (budget 2 D e n:ℝ) := by
      apply hh.trans
      apply le_trans _ (Nat.le_ceil _)
      dsimp [D]
      exact le_of_eq (by ring)
    exact_mod_cast abs_le.mp hfin

/-- Convergence in the two-sided graphon cut distance to the canonical
balanced model implies the paper's actual integer predicate for the graphs. -/
theorem propertyQ_of_cutDistance (G : (n : ℕ) → Graph n) (U : ℕ → GraphonI)
    {k : ℕ} [NeZero k]
    (hU : ∀ (n : ℕ) [NeZero n], (U n).toAEEqFun =ᵐ[volume.prod volume]
      fun z => adjacency (G n) (canonicalLabel n z.1) (canonicalLabel n z.2))
    (hlim : Tendsto (fun n => Graphon.cutDistance (U n) (canonicalModel k)) atTop (𝓝 0)) :
    Cut.PropertyQ G k := by
  let e := fun n : ℕ => Graphon.cutDistance (U n) (canonicalModel k) + ((n:ℝ)+1)⁻¹
  have hInv : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have he : Tendsto e atTop (𝓝 0) := by simpa [e] using hlim.add hInv
  have hpos (n : ℕ) : 0 ≤ e n := add_nonneg (Graphon.cutDistance_nonneg ..) (by positivity)
  apply propertyQ_of_rounded G (NeZero.pos k) e he (.of_forall hpos)
  filter_upwards [eventually_ge_atTop 1] with n hn
  letI : NeZero n := ⟨by omega⟩
  apply round_cutDistance volume (NeZero.pos k) (U n) (canonicalModel k)
    (canonicalLabel n) (measurable_canonicalLabel n) (fun a => by simpa [one_div] using canonicalLabel_mass n a)
    (canonicalLabel k) (measurable_canonicalLabel k) (fun i => by simpa [one_div] using canonicalLabel_mass k i)
    (adjacency (G n)) (hU n)
  · exact bundle_ae (balancedKernel (canonicalLabel k)) (measurable_balancedKernel (measurable_canonicalLabel k))
      (balancedKernel_symm _) (balancedKernel_unit _)
  · exact lt_add_of_pos_right _ (by positivity)

end ClusterAnalysis.Transfer
