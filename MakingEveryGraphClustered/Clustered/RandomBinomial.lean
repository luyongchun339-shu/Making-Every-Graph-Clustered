import Clustered.RandomMoments

/-! The exact two-variable generating function of the editing cost for
each fixed vertex partition in G(n,1/2). -/

namespace Clustered.RandomGraph

def product (xs : List α) (f : α → Int) : Int :=
  match xs with
  | [] => 1
  | x :: xs => f x * product xs f

private theorem prod_congr {f g : α → Int} (xs : List α) (h : ∀ x ∈ xs, f x = g x) :
    product xs f = product xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [product,h a (by simp),ih (fun x hx => h x (by simp [hx]))]

def misses (xs : List α) (f t : α → Bool) : Nat :=
  match xs with
  | [] => 0
  | x :: xs => (if f x = t x then 0 else 1) + misses xs f t

theorem misses_le (xs : List α) (f t : α → Bool) : misses xs f t ≤ xs.length := by
  induction xs <;> simp_all [misses] <;> split <;> omega

private def weight (xs : List α) (f t : α → Bool) (u v : Int) :=
  product xs (fun x => if f x = t x then u else v)

private theorem weight_powers (xs : List α) (f t : α → Bool) (u v : Int) :
    weight xs f t u v = u^(xs.length-misses xs f t) * v^(misses xs f t) := by
  induction xs with
  | nil => simp [weight,product,misses]
  | cons a xs ih =>
    have h := misses_le xs f t
    change (if f a = t a then u else v)*weight xs f t u v = _
    by_cases eq : f a = t a
    · simp only [eq,↓reduceIte,misses,Nat.zero_add,List.length_cons,ih]
      rw [show xs.length+1-misses xs f t = (xs.length-misses xs f t)+1 by omega,Int.pow_succ]
      grind only
    · simp only [eq,↓reduceIte,misses,List.length_cons,ih]
      rw [show xs.length+1-(1+misses xs f t) = xs.length-misses xs f t by omega,
        Nat.add_comm 1 (misses xs f t),Int.pow_succ]
      grind only

private theorem weight_total [DecidableEq α] (xs : List α) (hn : xs.Nodup) (t : α → Bool) (u v : Int) :
    sum (samples xs) (fun f => weight xs f t u v) = (u+v)^xs.length := by
  induction xs with
  | nil => simp [samples,weight,product]
  | cons a xs ih =>
    have h := List.nodup_cons.mp hn
    have he (s : Bool) (f : α → Bool) :
        weight (a::xs) (fun x => if x = a then s else f x) t u v =
          (if s = t a then u else v)*weight xs f t u v := by
      simp only [weight,product,ite_true]
      congr 1
      apply prod_congr
      intro x hx
      have hw : x ≠ a := fun eq => h.1 (eq ▸ hx)
      simp [hw]
    simp only [samples,sum_append,sum_map,he,sum_mul_left,ih h.2,List.length_cons,Int.pow_succ]
    cases t a <;> simp <;> grind only

def target (b : Partition n) (e : Key n) := decide (b e.1 = b e.2)

theorem cost_misses (b : Partition n) (f : Key n → Bool) :
    (graph f).cost b = misses (edges n) f (target b) := by
  have h (xs : List (Key n)) : ((misses xs f (target b)):Int) =
      sum xs (fun e => if f e = target b e then 0 else 1) := by
    induction xs <;> simp_all [misses] <;> split <;> simp_all
  have he := (graph f).cost_int b
  rw [← sum_keys] at he
  have hm := h (edges n)
  have hsum : sum (edges n) (fun e => if f e = target b e then (0:Int) else 1) =
      sum (edges n) (fun e => pairError (graph f).edge b e.1 e.2) := by
    apply sum_congr
    rintro ⟨x,y⟩ hi
    have hlt := keys_ordered (sorted_vertices n) hi
    have hne : x ≠ y := by omega
    simp [graph,pairError,key,hne,hlt,target]
  rw [hsum] at hm
  change ((graph f).cost b:Int) = sum (edges n) _ at he
  omega

/-- This homogeneous polynomial is the binomial distribution before division
by 2^M. In particular, every partition has the same cost distribution. -/
theorem cost_generating_function (n : Nat) (b : Partition n) (u v : Int) :
    sum (space n) (fun f => u^((edges n).length - (graph f).cost b) * v^((graph f).cost b)) =
      (u+v)^(edges n).length := by
  simp only [cost_misses,← weight_powers]
  exact weight_total _ (keys_nodup _ (vertices_nodup n)) (target b) u v

end Clustered.RandomGraph
