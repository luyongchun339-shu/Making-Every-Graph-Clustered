import Clustered.CutPaths
import Clustered.Runtime

/-! Uniform random graphs on labelled vertices. One fair bit is chosen for
each unordered vertex pair. Probability statements below are multiplied by
the sample space cardinality, so counting is exact in the Lean kernel. -/
namespace Clustered.RandomGraph
open Cut

def samples [DecidableEq α] : List α → List (α → Bool)
  | [] => [fun _ => false]
  | a :: xs =>
    (samples xs).map (fun f x => if x = a then true else f x) ++
    (samples xs).map (fun f x => if x = a then false else f x)

theorem samples_length [DecidableEq α] (xs : List α) : (samples xs).length = 2^xs.length := by
  induction xs <;> simp_all [samples,Nat.pow_succ] <;> omega

theorem sum_map (xs : List α) (f : α → β) (F : β → Int) :
    sum (xs.map f) F = sum xs (fun x => F (f x)) := by induction xs <;> simp_all

theorem sum_append (xs ys : List α) (f : α → Int) :
    sum (xs++ys) f = sum xs f + sum ys f := by induction xs <;> simp_all <;> omega

def keys : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x,y)) ++ keys xs

theorem keys_count (xs : List α) : (keys xs).length = pairVisits xs := by
  induction xs <;> simp_all [keys,pairVisits]

theorem keys_iff {xs : List α} {x y : α} (h : xs.Nodup) (he : x ≠ y) (hx : x ∈ xs) (hy : y ∈ xs) :
    (x,y) ∈ keys xs ∨ (y,x) ∈ keys xs := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with hx | hx <;> rcases List.mem_cons.mp hy with hy | hy
    · exact False.elim (he (hx.trans hy.symm))
    · subst a; exact Or.inl (by simp_all [keys])
    · subst a; exact Or.inr (by simp_all [keys])
    · have := ih (List.nodup_cons.mp h).2 hx hy
      simpa only [keys,List.mem_append] using this.imp Or.inr Or.inr

theorem keys_ordered {r : α → α → Prop} {xs : List α} (h : xs.Pairwise r)
    {x y : α} (hm : (x,y) ∈ keys xs) : r x y := by
  induction xs with
  | nil => simp [keys] at hm
  | cons a xs ih =>
    rcases List.pairwise_cons.mp h with ⟨hh,ht⟩
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_map.mp hm with ⟨z,hz,he⟩
      cases he
      exact hh _ hz
    · exact ih ht hm

theorem keys_left_mem {xs : List α} {x y : α} (h : (x,y) ∈ keys xs) : x ∈ xs := by
  induction xs with
  | nil => simp [keys] at h
  | cons a xs ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨z,_,he⟩ := List.mem_map.mp h
      cases he; simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem keys_nodup (xs : List α) (h : xs.Nodup) : (keys xs).Nodup := by
  induction xs with
  | nil => simp [keys]
  | cons a xs ih =>
    have hh := List.nodup_cons.mp h
    change List.Pairwise (· ≠ ·) ((xs.map (fun y => (a,y))) ++ keys xs)
    rw [List.pairwise_append]
    refine ⟨?_,ih hh.2,?_⟩
    · rw [List.pairwise_map]
      exact hh.2.imp (fun he hp => he (congrArg Prod.snd hp))
    · intro u hu v hv heq
      rcases List.mem_map.mp hu with ⟨t,ht,he⟩
      subst u; subst v
      exact hh.1 (keys_left_mem hv)

abbrev Key (n : Nat) := Fin n × Fin n
def edges (n : Nat) := keys (List.finRange n)
def space (n : Nat) := samples (edges n)
def key (x y : Fin n) : Key n := if x < y then (x,y) else (y,x)

theorem sorted_vertices (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simpa using hij

theorem key_mem {x y : Fin n} (h : x ≠ y) : key x y ∈ edges n := by
  obtain h' | h' := keys_iff (vertices_nodup n) h (mem_vertices x) (mem_vertices y)
  · have he := keys_ordered (sorted_vertices n) h'
    simpa [key,he,edges] using h'
  · have he := keys_ordered (sorted_vertices n) h'
    have hf : ¬ x < y := by omega
    simpa [key,hf,edges] using h'

theorem key_symm {x y : Fin n} : key x y = key y x := by
  by_cases h : x = y
  · subst y; rfl
  · by_cases h' : x < y <;> simp [key,h',show (y < x) = decide (¬ x < y) from by simp; omega]

def graph (f : Key n → Bool) : Graph n where
  edge x y := if x = y then false else f (key x y)
  symm x y := by simp only [eq_comm (a := x) (b := y),key_symm (x := x) (y := y)]
  loopless x := by simp

theorem key_eq_iff (x y u v : Fin n) : key x y = key u v ↔
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  by_cases h : x < y <;> by_cases h' : u < v <;>
    simp only [key,h,h',↓reduceIte,Prod.mk.injEq] <;> grind

def sgn (t : Bool) : Int := if t then -1 else 1

private def setBit [DecidableEq α] (f : α → Bool) (a : α) (t : Bool) (x : α) :=
  if x = a then t else f x

private theorem set_comm [DecidableEq α] (f : α → Bool) {a b : α} (hn : a ≠ b) (s t : Bool) :
    setBit (setBit f a s) b t = setBit (setBit f b t) a s := by
  funext x
  by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all [setBit]

/-- The contribution of an odd function of a single fair edge vanishes.
The other bits may enter through an arbitrary function. -/
theorem cancel [DecidableEq α] (xs : List α) (a : α) (ha : a ∈ xs) (F : (α → Bool) → Int)
    (hc : ∀ f : α → Bool, F (fun x => if x = a then true else f x) + F (fun x => if x = a then false else f x) = 0) :
    sum (samples xs) F = 0 := by
  induction xs generalizing F with
  | nil => simp at ha
  | cons b xs ih =>
    simp only [samples,sum_append,sum_map]
    by_cases he : a = b
    · subst b
      rw [← sum_add]
      exact (sum_congr _ (fun f _ => hc f)).trans (sum_zero _)
    · have hm := (List.mem_cons.mp ha).resolve_left he
      have h (t : Bool) : sum (samples xs) (fun f => F (setBit f b t)) = 0 := by
        apply ih hm
        intro f
        change F (setBit (setBit f a true) b t) + F (setBit (setBit f a false) b t) = 0
        rw [set_comm f he, set_comm f he]
        exact hc (setBit f b t)
      change sum (samples xs) (fun f => F (setBit f b true)) + sum (samples xs) (fun f => F (setBit f b false)) = 0
      rw [h true, h false]
      rfl

end Clustered.RandomGraph
