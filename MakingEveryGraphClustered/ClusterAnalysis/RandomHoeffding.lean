import Clustered.RandomUnion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

open Real
noncomputable section
namespace ClusterAnalysis.Random
open Clustered Clustered.RandomGraph

private def total (xs : List A) (f : A → ℝ) := (xs.map f).sum

private theorem total_cons (x : A) (xs : List A) (f : A → ℝ) : total (x::xs) f = f x+total xs f := rfl

private theorem total_congr (xs : List A) {f g : A → ℝ} (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g := by
  unfold total; rw [List.map_congr_left h]

private theorem total_mono (xs : List A) {f g : A → ℝ} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem total_scale (c : ℝ) (xs : List A) (f : A → ℝ) :
    total xs (fun x => c*f x) = c*total xs f := by
  induction xs with | nil => simp [total] | cons a xs ih => simp only [total_cons,ih]; ring

private theorem total_const (xs : List A) (c : ℝ) : total xs (fun _ => c) = xs.length*c := by
  induction xs with | nil => simp [total] | cons a xs ih => simp only [total_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one]; ring

private theorem total_add (xs : List A) (f g : A → ℝ) : total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with | nil => simp [total] | cons a xs ih => simp only [total_cons,ih]; ring

private theorem total_swap (xs : List A) (ys : List B) (f : A → B → ℝ) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total_const,total]
  | cons a xs ih =>
    change total ys (f a) + total xs (fun x => total ys (f x)) =
      total ys (fun y => f a y+total xs (fun x => f x y))
    rw [total_add,ih]

private theorem mgf [DecidableEq A] (xs : List A) (hxs : xs.Nodup) (b : A → Bool) (u : ℝ) :
    total (samples xs) (fun f => exp (u*(xs.length/2-(misses xs f b:ℝ)))) =
       (2*cosh (u/2))^xs.length := by
  induction xs with
  | nil => simp [total,samples,misses]
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hxs
    have miss (s : Bool) (f : A → Bool) : misses xs (fun x => if x=a then s else f x) b = misses xs f b := by
      clear ih ht hxs
      induction xs with
      | nil => rfl
      | cons y ys ih =>
        simp only [List.mem_cons,not_or] at ha
        simp [misses,Ne.symm ha.1,ih ha.2]
    let tail := fun f => exp (u*(xs.length/2-(misses xs f b:ℝ)))
    have split_term (s : Bool) (f : A → Bool) :
        exp (u*((a::xs).length/2-(misses (a::xs) (fun x => if x=a then s else f x) b:ℝ))) =
        (if s=b a then exp (u/2) else exp (-(u/2)))*tail f := by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,misses,if_pos rfl,miss]
      by_cases h : s=b a <;> simp only [h,↓reduceIte,Nat.zero_add,Nat.cast_add,Nat.cast_one,tail] <;>
        rw [←Real.exp_add] <;> congr 1 <;> ring
    have split_total (s : Bool) :
        total ((samples xs).map (fun f x => if x=a then s else f x))
            (fun f => exp (u*((a::xs).length/2-(misses (a::xs) f b:ℝ)))) =
          (if s=b a then exp (u/2) else exp (-(u/2)))*total (samples xs) tail := by
      unfold total; rw [List.map_map]
      change total (samples xs) _ = _
      exact (total_congr _ (fun f _ => split_term s f)).trans (total_scale _ _ tail)
    have append (l₁ l₂ : List (A → Bool)) (F : (A → Bool) → ℝ) :
        total (l₁++l₂) F = total l₁ F + total l₂ F := by simp [total]
    rw [samples,append,split_total,split_total]
    change _*total (samples xs) (fun f => exp (u*(xs.length/2-(misses xs f b:ℝ)))) + _ = _
    change _*total (samples xs) tail + _*total (samples xs) tail = _
    have hv : total (samples xs) tail = (2*cosh (u/2))^xs.length := ih ht
    rw [hv,List.length_cons,pow_succ]
    cases b a <;> simp only [↓reduceIte,Bool.false_eq_true,Bool.true_eq_false] <;> rw [Real.cosh_eq] <;> ring

/-- The probability of a predicate in the finite uniform random graph model,
one fair bit for each unordered vertex pair. -/
def prob (n : ℕ) (P : Graph n → Prop) : ℝ := by
  classical
  exact total (space n) (fun f => if P (graph f) then 1 else 0)/(2:ℝ)^(edges n).length

/-- The one-sided Hoeffding estimate for the editing cost of a fixed partition. -/
theorem fixed_hoeffding (n : ℕ) (b : Partition n) (t : ℝ) (ht : 0≤t) (hm : 0<(edges n).length) :
    prob n (fun H => (H.cost b:ℝ) < (edges n).length/2 - t) ≤
      exp (-(2*t^2)/(edges n).length) := by
  classical
  let m := (edges n).length
  let u := 4*t/(m:ℝ)
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hu : 0≤u := by dsimp [u]; positivity
  have he := mgf (edges n) (keys_nodup _ (vertices_nodup n)) (target b) u
  simp only [←cost_misses] at he
  let F := fun f : Key n → Bool => exp (u*((m:ℝ)/2-((graph f).cost b:ℝ)))
  have M : total (space n) F = (2*cosh (u/2))^m := he
  have h : total (space n) (fun f => if ((graph f).cost b:ℝ)<(m:ℝ)/2-t then 1 else 0) ≤
      exp (-(u*t))*total (space n) F := by
    rw [←total_scale]
    apply total_mono
    intro f _
    split
    · rename_i hh
      dsimp [F]
      rw [←Real.exp_add,Real.one_le_exp_iff]
      exact (by nlinarith [mul_nonneg hu (show 0≤(m:ℝ)/2-((graph f).cost b:ℝ)-t by linarith)])
    · dsimp [F]; positivity
  have hcosh := pow_le_pow_left₀ (Real.cosh_pos (u/2)).le (Real.cosh_le_exp_half_sq (u/2)) m
  change total (space n) _/(2:ℝ)^m ≤ _
  calc
    _ ≤ (exp (-(u*t))*(2*cosh (u/2))^m)/(2:ℝ)^m :=
      div_le_div_of_nonneg_right (M ▸ h) (by positivity)
    _ = exp (-(u*t))*(cosh (u/2))^m := by rw [mul_pow]; field_simp
    _ ≤ exp (-(u*t))*(exp ((u/2)^2/2))^m := mul_le_mul_of_nonneg_left hcosh (by positivity)
    _ = _ := by rw [←Real.exp_nat_mul,←Real.exp_add]; congr 1; dsimp [u,m]; field_simp; ring

/-- The manuscript's choice of deviation, written as √(n³)√(log n). -/
def threshold (n : ℕ) := Real.sqrt ((n:ℝ)^3) * Real.sqrt (Real.log n)

theorem fixed_fourth_power (n : ℕ) (hn : 2≤n) (b : Partition n) :
    prob n (fun H => (H.cost b:ℝ) < (edges n).length/2 - threshold n) ≤ ((n:ℝ)^(4*n))⁻¹ := by
  have he := pairVisits_formula (List.finRange n)
  rw [←keys_count] at he
  change 2*(edges n).length + (List.finRange n).length = (List.finRange n).length^2 at he
  rw [List.length_finRange] at he
  have hm : 0<(edges n).length := by nlinarith
  have hm' : (0:ℝ)<(edges n).length := by exact_mod_cast hm
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hL := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1≤n))
  apply (fixed_hoeffding n b (threshold n) (by unfold threshold; positivity) hm).trans
  have hval : ((n:ℝ)^(4*n))⁻¹ = exp (-((4*n:ℕ):ℝ)*log n) := by
    rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hn']
  rw [hval,Real.exp_le_exp,div_le_iff₀ hm']
  have hs : (threshold n)^2 = (n:ℝ)^3*log n := by
    rw [threshold,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hL]
  have hem : (2:ℝ)*(edges n).length+(n:ℝ)=(n:ℝ)^2 := by exact_mod_cast he
  rw [hs]
  push_cast
  nlinarith [mul_nonneg (show 0≤(n:ℝ)*log n by positivity) (show 0≤(n:ℝ) by positivity),
    congrArg (fun z : ℝ => z*((n:ℝ)*log n)) hem]

private def indicator (P : Prop) : ℝ := by classical exact if P then 1 else 0

private theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by classical unfold indicator; split <;> norm_num

private theorem entry_le_total (xs : List A) (f : A → ℝ) (h : ∀ a, 0≤f a) {a : A} (ha : a ∈ xs) :
    f a ≤ total xs f := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rw [total_cons]
    have hn : 0 ≤ total xs f := by
      apply le_trans _ (total_mono xs (f:=fun _ => 0) (fun x _ => h x))
      simp [total]
    rcases List.mem_cons.mp ha with rfl | h'
    · linarith
    · linarith [ih h',h b]

/-- Applying the fixed-partition bound to all n^n labelled partitions, in the
same probability space, gives the stated bound for the optimum. -/
theorem union_third_power (n : ℕ) (hn : 2≤n) :
    prob n (fun H => (H.tau:ℝ) < (edges n).length/2 - threshold n) ≤ ((n:ℝ)^(3*n))⁻¹ := by
  classical
  let T := ((edges n).length:ℝ)/2-threshold n
  let g := fun (b : Partition n) (f : Key n → Bool) => indicator (((graph f).cost b:ℝ)<T)
  have hp (f : Key n → Bool) : indicator (((graph f).tau:ℝ)<T) ≤ total (partitions n) (fun b => g b f) := by
    obtain ⟨b,hb,he⟩ := minimizer_in_list (graph f)
    rw [←he]
    exact entry_le_total _ (fun b => g b f) (fun _ => indicator_nonneg _) hb
  have hu := total_mono (space n) (fun f _ => hp f)
  rw [total_swap] at hu
  let v := ((n:ℝ)^(4*n))⁻¹
  let M := (2:ℝ)^(edges n).length
  have hM : 0<M := by dsimp [M]; positivity
  have hB (b : Partition n) : total (space n) (g b) ≤ v*M :=
    (div_le_iff₀ hM).mp (fixed_fourth_power n hn b)
  have hh := total_mono (partitions n) (fun b _ => hB b)
  rw [total_const,partitions_length,Nat.cast_pow] at hh
  change total (space n) (fun f => indicator (((graph f).tau:ℝ)<T))/M ≤ _
  apply (div_le_iff₀ hM).mpr
  apply (hu.trans hh).trans
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have he : 4*n = n+3*n := by omega
  dsimp [v]
  rw [he,pow_add]
  exact le_of_eq (by field_simp)

theorem prob_count (n : ℕ) (P : Graph n → Prop) [DecidablePred P] :
    prob n P = (sum (space n) (fun f => flag (P (graph f))):ℝ)/(2:ℝ)^(edges n).length := by
  have h (xs : List (Key n → Bool)) : total xs (fun f => if P (graph f) then 1 else 0) =
      (sum xs (fun f => flag (P (graph f))):ℝ) := by
    induction xs with
    | nil => simp [total]
    | cons a xs ih =>
      rw [total_cons,sum_cons,Int.cast_add,ih]
      by_cases ha : P (graph a) <;> simp [flag,ha]
  apply congrArg (fun z : ℝ => z/(2:ℝ)^(edges n).length)
  apply Eq.trans _ (h _)
  apply total_congr
  intro f _
  by_cases H : P (graph f) <;> simp [H]

theorem prob_nonnegative (n : ℕ) (P : Graph n → Prop) : 0 ≤ prob n P := by
  classical
  rw [prob_count]
  have hh := sum_nonneg (space n) (fun f _ => flag_nonneg (P (graph f)))
  positivity

theorem prob_mono (n : ℕ) {P Q : Graph n → Prop} (h : ∀ G, P G → Q G) : prob n P ≤ prob n Q := by
  classical
  rw [prob_count,prob_count]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Cut.sum_mono (space n) (f:=fun f => flag (P (graph f))) (g:=fun f => flag (Q (graph f))) (fun f _ => by
    by_cases hP : P (graph f)
    · simp [flag,hP,h _ hP]
    · simpa [flag,hP] using flag_nonneg (Q (graph f)))

theorem prob_or_le (n : ℕ) (P Q : Graph n → Prop) :
    prob n (fun G => P G ∨ Q G) ≤ prob n P + prob n Q := by
  classical
  rw [prob_count,prob_count,prob_count,←add_div,←Int.cast_add,←sum_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Cut.sum_mono (space n) (f:=fun f => flag (P (graph f) ∨ Q (graph f))) (g:=fun f => flag (P (graph f)) + flag (Q (graph f))) (fun f _ => by
    by_cases hp : P (graph f) <;> by_cases hq : Q (graph f) <;> simp [flag,hp,hq])

end ClusterAnalysis.Random
