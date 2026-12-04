import Clustered.RandomGraph

/-! Unnormalized expectation of the induced path count in G(n,1/2).
Uniform independence of different edges is proved by cancellation in
the actual sample space. -/
namespace Clustered.RandomGraph

private theorem monos [DecidableEq α] (X : List α) (a b c : α) (ha : a ∈ X)
    (hab : a ≠ b) (hac : a ≠ c) :
    sum (samples X) (fun f => sgn (f a)) = 0 ∧
    sum (samples X) (fun f => sgn (f a)*sgn (f b)) = 0 ∧
    sum (samples X) (fun f => sgn (f a)*sgn (f b)*sgn (f c)) = 0 := by
  refine ⟨cancel X a ha _ (fun _ => by simp [sgn]),cancel X a ha _ ?_,cancel X a ha _ ?_⟩ <;>
    intro f <;> simp [Ne.symm hab, Ne.symm hac, sgn] <;> grind

theorem triple_expectation (x y z : Fin n) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    8*sum (space n) (fun f => p3 (graph f).edge x y z) = 3*((space n).length:Int) := by
  let a := key x y
  let b := key y z
  let c := key z x
  have hab : a ≠ b := by simp_all [a,b,key_eq_iff,Ne.symm]
  have hbc : b ≠ c := by simp_all [b,c,key_eq_iff,Ne.symm]
  have hca : c ≠ a := by simp_all [c,a,key_eq_iff,Ne.symm]
  have ha := monos (edges n) a b c (key_mem xy) hab (Ne.symm hca)
  have hb := monos (edges n) b c a (key_mem yz) hbc (Ne.symm hab)
  have hc := monos (edges n) c a b (key_mem zx) hca (Ne.symm hbc)
  have he (f : Key n → Bool) : 8*p3 (graph f).edge x y z =
    3 - sgn (f a) - sgn (f b) - sgn (f c) -
    sgn (f a)*sgn (f b) - sgn (f b)*sgn (f c) - sgn (f c)*sgn (f a) +
    3*(sgn (f a)*sgn (f b)*sgn (f c)) := by
    simp only [p3,graph,xy,yz,zx,or_self,↓reduceIte]
    change 8*(if (f a).toNat+(f b).toNat+(f c).toNat=2 then (1:Int) else 0) = _
    cases f a <;> cases f b <;> cases f c <;> decide
  rw [← sum_mul_left]
  simp only [he,sum_const,sum_sub,sum_add,sum_mul_left,space]
  omega

theorem sum_keys (xs : List α) (f : α → α → Int) :
    sum (keys xs) (fun p => f p.1 p.2) = pairs xs f := by
  induction xs <;> simp_all [keys,pairs,sum_append,sum_map]

def tripleKeys : List α → List (α × α × α)
  | [] => []
  | x :: xs => (keys xs).map (fun yz => (x,yz)) ++ tripleKeys xs

theorem sum_tripleKeys (xs : List α) (f : α → α → α → Int) :
    sum (tripleKeys xs) (fun p => f p.1 p.2.1 p.2.2) = triples xs f := by
  induction xs <;> simp_all [tripleKeys,triples,sum_append,sum_map,sum_keys]

theorem tripleKeys_good {xs : List α} {r : α → α → Prop} (h : xs.Pairwise r)
    {x y z : α} (hm : (x,y,z) ∈ tripleKeys xs) : r x y ∧ r y z ∧ r x z := by
  induction xs with
  | nil => simp [tripleKeys] at hm
  | cons v xs ih =>
    rcases List.pairwise_cons.mp h with ⟨hh,ht⟩
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_map.mp hm with ⟨⟨y',z'⟩,hyz,he⟩
      cases he
      have hy := keys_left_mem hyz
      have hz {a b : α} {l : List α} (hw : (a,b) ∈ keys l) : b ∈ l := by
        induction l with
        | nil => simp [keys] at hw
        | cons u l ih =>
          rcases List.mem_append.mp hw with hw | hw
          · obtain ⟨w,hw,he⟩ := List.mem_map.mp hw
            cases he
            exact List.mem_cons_of_mem _ hw
          · exact List.mem_cons_of_mem _ (ih hw)
      exact ⟨hh _ hy,keys_ordered ht hyz,hh _ (hz hyz)⟩
    · exact ih ht hm

/-- The expected count is exactly three eighths per unordered triple. -/
theorem paths_expectation (n : Nat) :
    8*sum (space n) (fun f => ((graph f).paths:Int)) =
      (space n).length * (3*((tripleKeys (List.finRange n)).length:Int)) := by
  let X := space n
  let T := tripleKeys (List.finRange n)
  have hp (f : Key n → Bool) : ((graph f).paths:Int) = sum T (fun t => p3 (graph f).edge t.1 t.2.1 t.2.2) :=
    (graph f).paths_int.trans (sum_tripleKeys _ _).symm
  rw [show 8*sum (space n) (fun f => ((graph f).paths:Int)) =
      sum T (fun t => 8*sum X (fun f => p3 (graph f).edge t.1 t.2.1 t.2.2)) from by
    simp only [hp]; rw [sum_swap,← sum_mul_left]]
  have hj : sum T (fun t => 8*sum X (fun f => p3 (graph f).edge t.1 t.2.1 t.2.2)) =
      sum T (fun _ => 3*(X.length:Int)) := by
    apply sum_congr
    rintro ⟨x,y,z⟩ hm
    have h := tripleKeys_good (vertices_nodup n) hm
    exact triple_expectation x y z h.1 h.2.1 (Ne.symm h.2.2)
  rw [hj,sum_const]
  change (T.length:Int)*(3*(X.length:Int)) = (X.length:Int)*(3*(T.length:Int))
  grind

theorem tripleKeys_count (xs : List α) :
    6*(tripleKeys xs).length + 3*xs.length^2 = xs.length^3 + 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hp := pairVisits_formula xs
    simp only [tripleKeys,List.length_append,List.length_map,keys_count,List.length_cons]
    grind

end Clustered.RandomGraph
