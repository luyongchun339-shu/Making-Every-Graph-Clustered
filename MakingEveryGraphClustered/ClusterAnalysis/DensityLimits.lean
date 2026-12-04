import Clustered.Scope
import Mathlib.Tactic

open Filter
open scoped Topology
noncomputable section
namespace ClusterAnalysis
open Clustered

def editDensity (G : (n : ℕ) → Graph n) (n : ℕ) : ℝ := ((G n).tau:ℝ)/(n:ℝ)^2
def pathDensity (G : (n : ℕ) → Graph n) (n : ℕ) : ℝ := ((G n).paths:ℝ)/(n:ℝ)^3

private theorem compare_densities (G : (n : ℕ) → Graph n) {r n m : ℕ} (hr : 0<r) (hn : 0<n) (hm : 0<m) :
    r*((G n).tau*m^2) ≤ r*((G m).tau*n^2)+n^2*m^2 ↔ editDensity G n-editDensity G m ≤ 1/(r:ℝ) := by
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  rw [show editDensity G n-editDensity G m = (((G n).tau:ℝ)*m^2-((G m).tau:ℝ)*n^2)/((n:ℝ)^2*m^2) by
    unfold editDensity; field_simp]
  rw [div_le_div_iff₀ (by positivity) hr']
  constructor
  · intro h
    have hh : (r:ℝ)*((G n).tau*m^2) ≤ r*((G m).tau*n^2)+(n:ℝ)^2*m^2 := by exact_mod_cast h
    linarith
  · intro h
    have hh : (r:ℝ)*((G n).tau*m^2) ≤ r*((G m).tau*n^2)+(n:ℝ)^2*m^2 := by linarith
    exact_mod_cast hh

theorem densityConverges_iff (G : (n : ℕ) → Graph n) :
    Cut.DensityConverges G ↔ ∃ d : ℝ, Tendsto (editDensity G) atTop (𝓝 d) := by
  constructor
  · intro h
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro eps heps
    obtain ⟨r,hr⟩ := exists_nat_one_div_lt heps
    obtain ⟨N,hN⟩ := h (r+1)
    refine ⟨N+1,fun n hn m hm => ?_⟩
    have h1 := (compare_densities G (by omega : 0<r+1) (by omega : 0<n) (by omega : 0<m)).mp (hN n (by omega) m (by omega))
    have h2 := (compare_densities G (by omega : 0<r+1) (by omega : 0<m) (by omega : 0<n)).mp (hN m (by omega) n (by omega))
    simp only [Nat.cast_add,Nat.cast_one] at h1 h2
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  · rintro ⟨d,hd⟩ r
    by_cases hr : r=0
    · subst r; exact ⟨0,fun _ _ _ _ => by simp⟩
    have hp : 0 < (1/(r:ℝ)) := by positivity
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hd.cauchySeq _ hp
    refine ⟨N+1,fun n hn m hm => ?_⟩
    apply (compare_densities G (by omega) (by omega) (by omega)).mpr
    exact (le_abs_self _).trans (le_of_lt (by simpa [Real.dist_eq] using hN n (by omega) m (by omega)))

theorem density_positive_iff (G : (n : ℕ) → Graph n) {d : ℝ} (hd : Tendsto (editDensity G) atTop (𝓝 d)) :
    Cut.PositiveDensity G ↔ 0<d := by
  constructor
  · rintro ⟨s,hs,N,hN⟩
    have hs' : (0:ℝ)<s := by exact_mod_cast hs
    apply lt_of_lt_of_le (show 0<1/(s:ℝ) by positivity)
    apply ge_of_tendsto hd
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have h : (n:ℝ)^2 ≤ (s:ℝ)*(G n).tau := by exact_mod_cast hN n (by omega)
    unfold editDensity
    rw [div_le_div_iff₀ hs' (by positivity)]
    linarith
  · intro hdpos
    obtain ⟨r,hr⟩ := exists_nat_one_div_lt hdpos
    refine ⟨r+1,by omega,?_⟩
    apply eventually_atTop.mp
    filter_upwards [hd.eventually_const_lt hr,eventually_ge_atTop 1] with n hn hnpos
    have hn' : (0:ℝ)<n := by exact_mod_cast hnpos
    have h := (div_lt_div_iff₀ (by positivity : 0<(r:ℝ)+1) (by positivity : 0<(n:ℝ)^2)).mp hn
    have h' : (n:ℝ)^2 ≤ (r+1:ℕ)*(G n).tau := by push_cast; linarith
    exact_mod_cast h'

private theorem paths_cap (G : Graph n) : G.paths ≤ n^3 := by
  have hh : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, p3 G.edge x y z) ≤
      (∑ _ : Fin n, ∑ _ : Fin n, ∑ _ : Fin n, (1:Int)) := by
    gcongr with x _ y _ z _
    unfold p3; split <;> first | decide | (split <;> decide)
  have aux (f : Fin n → Int) : sum (List.finRange n) f = ∑ i, f i := by
    classical
    have he (xs : List (Fin n)) (h : xs.Nodup) : sum xs f = ∑ i ∈ xs.toFinset, f i := by
      induction xs with
      | nil => simp
      | cons a l ih =>
        have h' := List.nodup_cons.mp h
        simp [h'.1,ih h'.2]
    simpa using he _ (vertices_nodup _)
  have hp := G.ordered_paths
  simp only [aux] at hp
  rw [hp] at hh
  have he : (G.paths:Int) ≤ (n:Int)^3 := by
    simpa [pow_succ,mul_assoc] using (show (G.paths:Int) ≤ _ from (by omega : (G.paths:Int) ≤ 6*G.paths).trans hh)
  exact_mod_cast he

theorem normalized_gap_tendsto (G : (n : ℕ) → Graph n) (hs : Cut.RelativelySharp G) :
    Tendsto (fun n => pathDensity G n-(editDensity G n)^2) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  obtain ⟨r,hr⟩ := exists_nat_one_div_lt heps
  obtain ⟨N,hN⟩ := hs (r+1)
  refine ⟨N+1,fun n hn => ?_⟩
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have he := hN n (by omega)
  have hlow := (G n).tau_bound
  have hnat : n*(G n).paths ≤ n^4 := by simpa [pow_succ,mul_comm,mul_assoc] using Nat.mul_le_mul_left n (paths_cap (G n))
  have hh : ((r:ℝ)+1)*((n:ℝ)*(G n).paths-((G n).tau:ℝ)^2) ≤ (n:ℝ)^4 := by
    exact_mod_cast (show ((r:ℕ)+1)*(n*(G n).paths-(G n).tau^2) ≤ n^4 from he.trans hnat)
  have hlow' : ((G n).tau:ℝ)^2 ≤ (n:ℝ)*(G n).paths := by exact_mod_cast hlow
  have h₀ : pathDensity G n-(editDensity G n)^2 =
      ((n:ℝ)*(G n).paths-((G n).tau:ℝ)^2)/(n:ℝ)^4 := by
    unfold pathDensity editDensity
    field_simp
  rw [Real.dist_eq,sub_zero,h₀,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hlow') (by positivity))]
  apply lt_of_le_of_lt _ hr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem density_limits (G : (n : ℕ) → Graph n) (hd : Cut.DensityConverges G)
    (hp : Cut.PositiveDensity G) (hs : Cut.RelativelySharp G) :
    ∃ d : ℝ, 0<d ∧ Tendsto (editDensity G) atTop (𝓝 d) ∧ Tendsto (pathDensity G) atTop (𝓝 (d^2)) := by
  obtain ⟨d,hd⟩ := (densityConverges_iff G).mp hd
  refine ⟨d,(density_positive_iff G hd).mp hp,hd,?_⟩
  have h := (normalized_gap_tendsto G hs).add (hd.pow 2)
  simpa using h

theorem small_real_limit (p : ℕ) (f : ℕ → Int) (hs : Cut.Small p f) :
    Tendsto (fun n => (f n:ℝ)/(n:ℝ)^p) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  obtain ⟨r,hr⟩ := exists_nat_one_div_lt heps
  obtain ⟨N,hN⟩ := hs (r+1)
  refine ⟨N+1,fun n hn => ?_⟩
  obtain ⟨hl,hu⟩ := hN n (by omega)
  have hl' : -((n:ℝ)^p) ≤ ((r:ℝ)+1)*(f n:ℝ) := by exact_mod_cast hl
  have hu' : ((r:ℝ)+1)*(f n:ℝ) ≤ (n:ℝ)^p := by exact_mod_cast hu
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt _ hr
  rw [abs_le]
  constructor
  · rw [←neg_div,div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

private theorem density_of_scaled {p : ℕ} (f : ℕ → ℕ) {C : ℕ} (hC : 0<C)
    (h : Cut.Small p (fun n => (C:Int)*(f n:Int)-(n:Int)^p)) :
    Tendsto (fun n => (f n:ℝ)/(n:ℝ)^p) atTop (𝓝 (1/(C:ℝ))) := by
  have hg := small_real_limit _ _ h
  have hc' : (C:ℝ) ≠ 0 := by positivity
  have hlim := (hg.add_const 1).div_const (C:ℝ)
  apply (show Tendsto _ atTop (𝓝 (1/(C:ℝ))) by simpa using hlim).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  field_simp
  ring

theorem propertyQ_real_limits (G : (n : ℕ) → Graph n) {k : ℕ} (hk : 0<k) (hQ : Cut.PropertyQ G k) :
    Tendsto (editDensity G) atTop (𝓝 (1/(4*(k:ℝ)))) ∧
    Tendsto (pathDensity G) atTop (𝓝 (1/(16*(k:ℝ)^2))) := by
  obtain ⟨hτ,hp⟩ := Cut.propertyQ_densities G k hQ
  constructor
  · unfold editDensity
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using density_of_scaled (p:=2) (C:=4*k) (fun n => (G n).tau)
      (by positivity) (by simpa using hτ)
  · unfold pathDensity
    simpa only [Nat.cast_mul,Nat.cast_ofNat,pow_two,mul_assoc] using
      density_of_scaled (p:=3) (C:=16*(k*k)) (fun n => (G n).paths) (by positivity) (by simpa using hp)

/-- At positive edit density the integer formulation of relative sharpness is
equivalent to the usual real limit of the ratio in the manuscript. -/
theorem relativelySharp_iff_ratio (G : (n : ℕ) → Graph n) {d : ℝ} (hd : 0<d)
    (ht : Tendsto (editDensity G) atTop (𝓝 d)) :
    Cut.RelativelySharp G ↔ Tendsto (fun n => ((G n).tau:ℝ)^2 / ((n:ℝ)*(G n).paths)) atTop (𝓝 1) := by
  constructor
  · intro hs
    have hp : Tendsto (pathDensity G) atTop (𝓝 (d^2)) := by
      simpa using (normalized_gap_tendsto G hs).add (ht.pow 2)
    have hr := (ht.pow 2).div hp (show d^2≠0 by positivity)
    apply (show Tendsto _ atTop (𝓝 (1:ℝ)) by simpa [div_self (show d^2≠0 by positivity)] using hr).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    dsimp [editDensity,pathDensity]
    by_cases hz : (G n).paths=0
    · simp [hz]
    · field_simp
  · intro hr r
    by_cases hr0 : r=0
    · subst r; exact ⟨0,fun n _ => by simp⟩
    have hr' : 0<(r:ℝ) := by positivity
    have h₁ : 1-1/(r:ℝ)<1 := by linarith [one_div_pos.mpr hr']
    apply eventually_atTop.mp
    filter_upwards [hr.eventually_const_lt h₁,ht.eventually_const_lt hd,eventually_ge_atTop 1] with n hn ht' hnpos
    have ht0 : (G n).tau ≠ 0 := by intro hh; simp [editDensity,hh] at ht'
    have hτ := (G n).tau_bound
    have hmul : 0 < n*(G n).paths := lt_of_lt_of_le (by positivity) hτ
    have hm' : 0 < (n:ℝ)*(G n).paths := by exact_mod_cast hmul
    have hh := (lt_div_iff₀ hm').mp hn
    have hrh := mul_lt_mul_of_pos_left hh hr'
    have he : (r:ℝ)*(1-1/(r:ℝ)) = r-1 := by field_simp
    have hh' : (r:ℝ)*((n:ℝ)*(G n).paths-((G n).tau:ℝ)^2) ≤ n*(G n).paths := by
      rw [←mul_assoc,he] at hrh
      linarith
    exact_mod_cast hh'

end ClusterAnalysis
