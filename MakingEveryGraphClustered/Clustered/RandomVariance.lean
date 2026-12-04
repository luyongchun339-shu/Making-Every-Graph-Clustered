import Clustered.RandomSharpness

/-! Induced-path concentration by the pair-overlap argument. Two triples
whose edge sets are disjoint have zero covariance. At most 18n unordered
triples meet a given triple in two vertices (a deliberately loose bound).
The resulting variance is O(n⁴). -/
namespace Clustered.RandomGraph
open Cut

abbrev Triple (n : Nat) := Fin n × Fin n × Fin n
def centered (f : Key n → Bool) (t : Triple n) : Int := 8*p3 (graph f).edge t.1 t.2.1 t.2.2 - 3

private def write (f : α → Bool) [DecidableEq α] (a : α) (s : Bool) (x : α) :=
  if x = a then s else f x

private theorem canceled (a : Key n) (ha : a ∈ edges n) (F : (Key n → Bool) → Int)
    (hF : ∀ f s, F (write f a s) = F f) (H : (Key n → Bool) → Int)
    (hH : ∀ f s, H (write f a s) = H f) :
    sum (space n) (fun f => sgn (f a)*H f*F f) = 0 := by
  apply cancel _ a ha
  intro f
  change sgn (write f a true a)*H (write f a true)*F (write f a true) +
    sgn (write f a false a)*H (write f a false)*F (write f a false) = 0
  rw [hF,hF,hH,hH]
  simp [write,sgn]; grind only

private theorem corr_zero (x y z : Fin n) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (F : (Key n → Bool) → Int)
    (hh : ∀ a ∈ [key x y,key y z,key z x], ∀ f s, F (write f a s) = F f) :
    sum (space n) (fun f => centered f (x,y,z)*F f) = 0 := by
  let a := key x y; let b := key y z; let c := key z x
  have ha : a ≠ b := by simp_all [a,b,key_eq_iff,Ne.symm]
  have hb : b ≠ c := by simp_all [b,c,key_eq_iff,Ne.symm]
  have hc : c ≠ a := by simp_all [c,a,key_eq_iff,Ne.symm]
  have hF (u : Key n) (hu : u=a ∨ u=b ∨ u=c) :
      ∀ f s, F (write f u s) = F f := hh u (by simpa [a,b,c] using hu)
  have h₁ (u : Key n) (hu : u=a ∨ u=b ∨ u=c) (hm : u ∈ edges n) :
      sum (space n) (fun f => sgn (f u)*F f) = 0 := by
    simpa using canceled u hm F (hF u hu) (fun _ => 1) (by simp)
  have h₂ (u v : Key n) (hu : u=a ∨ u=b ∨ u=c) (hm : u ∈ edges n) (hne : u ≠ v) :
      sum (space n) (fun f => sgn (f u)*sgn (f v)*F f) = 0 :=
    canceled u hm F (hF u hu) (fun f => sgn (f v)) (by simp [write,Ne.symm hne])
  have h₃ := canceled a (key_mem xy) F (hF _ (by simp)) (fun f => sgn (f b)*sgn (f c))
    (by simp [write,Ne.symm ha,hc])
  have hxy := h₁ a (by simp) (key_mem xy)
  have hyz := h₁ b (by simp) (key_mem yz)
  have hzx := h₁ c (by simp) (key_mem zx)
  have hab := h₂ a b (by simp) (key_mem xy) ha
  have hbc := h₂ b c (by simp) (key_mem yz) hb
  have hca := h₂ c a (by simp) (key_mem zx) hc
  have eq (f : Key n → Bool) : centered f (x,y,z)*F f =
      0 - sgn (f a)*F f - sgn (f b)*F f - sgn (f c)*F f -
      sgn (f a)*sgn (f b)*F f - sgn (f b)*sgn (f c)*F f - sgn (f c)*sgn (f a)*F f +
      3*(sgn (f a)*(sgn (f b)*sgn (f c))*F f) := by
    simp only [centered,p3,graph,xy,yz,zx,or_self,↓reduceIte]
    change (8*(if (f a).toNat+(f b).toNat+(f c).toNat=2 then (1:Int) else 0)-3)*F f = _
    cases f a <;> cases f b <;> cases f c <;> simp [sgn] <;> omega
  simp only [eq,sum_add,sum_sub,sum_zero,sum_mul_left,h₃,hxy,hyz,hzx,hab,hbc,hca]
  decide

private def containsPairs (x y : Fin n) : List (Triple n) :=
  (List.finRange n).flatMap fun v => [(x,y,v),(y,x,v),(x,v,y),(y,v,x),(v,x,y),(v,y,x)]

private theorem contains_length (x y : Fin n) : (containsPairs x y).length = 6*n := by
  have hh (xs : List (Fin n)) : (xs.flatMap (fun v => [(x,y,v),(y,x,v),(x,v,y),(y,v,x),(v,x,y),(v,y,x)])).length = 6*xs.length := by
    induction xs <;> simp_all [Nat.mul_add] <;> omega
  simpa [containsPairs] using hh (List.finRange n)

private theorem misses_edge (t : Triple n) (x y : Fin n) (h : t ∉ containsPairs x y) :
    key t.1 t.2.1 ≠ key x y ∧ key t.2.1 t.2.2 ≠ key x y ∧ key t.2.2 t.1 ≠ key x y := by
  rcases t with ⟨u,v,w⟩
  have h₁ := mt (fun (hh : (u,v,w) ∈ [(x,y,w),(y,x,w),(x,w,y),(y,w,x),(w,x,y),(w,y,x)]) =>
    List.mem_flatMap.mpr ⟨w,mem_vertices w,hh⟩) h
  have h₂ := mt (fun (hh : (u,v,w) ∈ [(x,y,u),(y,x,u),(x,u,y),(y,u,x),(u,x,y),(u,y,x)]) =>
    List.mem_flatMap.mpr ⟨u,mem_vertices u,hh⟩) h
  have h₃ := mt (fun (hh : (u,v,w) ∈ [(x,y,v),(y,x,v),(x,v,y),(y,v,x),(v,x,y),(v,y,x)]) =>
    List.mem_flatMap.mpr ⟨v,mem_vertices v,hh⟩) h
  change key u v ≠ key x y ∧ key v w ≠ key x y ∧ key w u ≠ key x y
  refine ⟨?_,?_,?_⟩
  · intro e
    rcases (key_eq_iff _ _ _ _).1 e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact h₁ (by simp)
  · intro e
    rcases (key_eq_iff _ _ _ _).1 e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact h₂ (by simp)
  · intro e
    rcases (key_eq_iff _ _ _ _).1 e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact h₃ (by simp)

private def neighbors (t : Triple n) := containsPairs t.1 t.2.1 ++ containsPairs t.2.1 t.2.2 ++ containsPairs t.2.2 t.1

private theorem pair_cov (t u : Triple n) (ht : t ∈ tripleKeys (List.finRange n)) (hu : u ∉ neighbors t) :
    sum (space n) (fun f => centered f t*centered f u) = 0 := by
  rcases t with ⟨x,y,z⟩
  have h := tripleKeys_good (vertices_nodup n) ht
  apply corr_zero x y z h.1 h.2.1 (Ne.symm h.2.2)
  intro e he f s
  simp only [neighbors,List.mem_append,not_or] at hu
  have hh (v w : Fin n) (hne : u ∉ containsPairs v w) :
      centered (write f (key v w) s) u = centered f u := by
    have hz := misses_edge u v w hne
    simp [centered,p3,graph,write,hz.1,hz.2.1,hz.2.2]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h | h | h <;> subst e
  · exact hh x y hu.1.1
  · exact hh y z hu.1.2
  · exact hh z x hu.2

private theorem triples_nodup (xs : List α) (h : xs.Nodup) : (tripleKeys xs).Nodup := by
  induction xs with
  | nil => simp [tripleKeys]
  | cons a xs ih =>
    have ha := List.nodup_cons.mp h
    change List.Pairwise (· ≠ ·) (_ ++ _)
    rw [List.pairwise_append]
    refine ⟨?_,ih ha.2,?_⟩
    · rw [List.pairwise_map]
      exact (keys_nodup xs ha.2).imp (fun he h => he (congrArg Prod.snd h))
    · intro v hv u hu hEq
      obtain ⟨z,_,he⟩ := List.mem_map.mp hv
      subst v; subst u
      have hleft {x : α} {zz : α × α} {l : List α} (hx : (x,zz) ∈ tripleKeys l) : x ∈ l := by
        induction l with
        | nil => simp [tripleKeys] at hx
        | cons b l ih =>
          rcases List.mem_append.mp hx with h | h
          · obtain ⟨q,_,hq⟩ := List.mem_map.mp h
            cases hq; simp
          · exact List.mem_cons_of_mem _ (ih h)
      exact ha.1 (hleft hu)

private theorem overlap_count [DecidableEq α] (T V : List α) (h : T.Nodup) :
    sum T (fun u => flag (u ∈ V)) ≤ (V.length:Int) := by
  have hpt (u : α) : flag (u ∈ V) ≤ sum V (fun v => flag (v=u)) := by
    by_cases hu : u ∈ V
    · have hh := le_sum_of_mem V (f := fun v => flag (v=u)) (fun v _ => flag_nonneg _) hu
      simpa [flag,hu] using hh
    · simp only [flag,hu,↓reduceIte]
      exact sum_nonneg _ (fun _ _ => flag_nonneg _)
  have hi := sum_mono T (fun u _ => hpt u)
  rw [sum_swap] at hi
  have hj (v : α) : sum T (fun u => flag (v=u)) ≤ 1 := by
    simp only [flag]
    rw [sum_filter_eq T h v (fun _ => 1)]
    split <;> decide
  have hh := sum_mono V (fun v _ => hj v)
  rw [sum_const, Int.mul_one] at hh
  exact Int.le_trans hi hh

theorem variance_bound (n : Nat) :
    let T := (tripleKeys (List.finRange n)).length
    sum (space n) (fun f => (8*((graph f).paths:Int)-3*T)^2) ≤
      ((space n).length:Int)*(25*18*(n:Int)*T) := by
  let X := space n
  let T := tripleKeys (List.finRange n)
  let Z := (X.length:Int)
  have hcenter (f : Key n → Bool) : 8*((graph f).paths:Int)-3*(T.length:Int) = sum T (centered f) := by
    have hh : sum T (fun t => 8*p3 (graph f).edge t.1 t.2.1 t.2.2 - 3) =
        8*((graph f).paths:Int)-3*(T.length:Int) := by
      rw [sum_sub,sum_mul_left,sum_const,sum_tripleKeys,←(graph f).paths_int]
      grind only
    exact hh.symm
  have hsquare (f : Key n → Bool) : (8*((graph f).paths:Int)-3*(T.length:Int))^2 =
      sum₂ T (fun t u => centered f t * centered f u) := by
    rw [hcenter]
    simp only [sum₂,sum_mul_left,sum_mul_right,Int.pow_succ,Int.pow_zero,Int.one_mul]
  let cov := fun t u : Triple n => sum X (fun f => centered f t*centered f u)
  have hpair (t u : Triple n) (ht : t ∈ T) :
      cov t u ≤ (25*Z)*flag (u ∈ neighbors t) := by
    by_cases h : u ∈ neighbors t
    · simp only [flag,h,↓reduceIte,Int.mul_one]
      have hh (f : Key n → Bool) : centered f t*centered f u ≤ 25 := by
        have he (w : Triple n) : centered f w = -3 ∨ centered f w = 5 := by
          unfold centered p3
          split <;> first | decide | (split <;> decide)
        rcases he t with ht | ht <;> rcases he u with hu | hu <;> rw [ht,hu] <;> decide
      have h₁ := sum_mono X (fun f _ => hh f)
      rw [sum_const] at h₁
      change sum X _ ≤ 25*(X.length:Int)
      rw [Int.mul_comm 25]
      exact h₁
    · have he : cov t u = 0 := pair_cov t u ht h
      simp [he,flag,h]
  have hrow (t : Triple n) (ht : t ∈ T) : sum T (cov t) ≤ (25*Z)*(18*n) := by
    have hh := sum_mono T (fun u _ => hpair t u ht)
    rw [sum_mul_left] at hh
    have hc := overlap_count T (neighbors t) (triples_nodup _ (vertices_nodup n))
    have hhCount : ((neighbors t).length:Int) = 18*(n:Int) := by simp [neighbors,contains_length]; omega
    rw [hhCount] at hc
    have hle : sum T (fun u => flag (u ∈ neighbors t)) ≤ 18*(n:Int) := by
      apply Int.le_trans _ hc
      apply Int.le_of_eq
      apply sum_congr
      intro u _
      by_cases h : u ∈ neighbors t <;> simp [flag,h]
    exact Int.le_trans hh (Int.mul_le_mul_of_nonneg_left hle (by dsimp [Z]; omega))
  have hh := sum_mono T hrow
  rw [sum_const] at hh
  have heq : sum X (fun f => (8*((graph f).paths:Int)-3*(T.length:Int))^2) = sum₂ T cov := by
    simp only [hsquare,sum₂]
    rw [sum_swap]
    exact sum_congr T (fun t _ => sum_swap X T (fun f u => centered f t*centered f u))
  change sum X (fun f => (8*((graph f).paths:Int)-3*(T.length:Int))^2) ≤ Z*(25*18*n*(T.length:Int))
  rw [heq]
  change sum₂ T cov ≤ _ at hh
  have hr : (T.length:Int)*((25*Z)*(18*n)) = Z*(25*18*n*(T.length:Int)) := by grind only
  rwa [hr] at hh

/-- The manuscript's Chebyshev estimate at threshold n^(5/2), expressed
as a squared event before division by the number of edge samples.
Its probability is at most 8/n for every positive n. -/
theorem paths_chebyshev (n : Nat) (hn : 0 < n) :
    (n:Int)*sum (space n) (fun f => flag (64*(n:Int)^5 ≤
      (8*((graph f).paths:Int)-3*((tripleKeys (List.finRange n)).length:Int))^2)) ≤
      8*((space n).length:Int) := by
  let T := (tripleKeys (List.finRange n)).length
  let X := space n
  let Z := (X.length:Int)
  let Y := fun f : Key n → Bool => (8*((graph f).paths:Int)-3*(T:Int))^2
  let B := fun f : Key n → Bool => flag (64*(n:Int)^5 ≤ Y f)
  have hp (f : Key n → Bool) : (64*(n:Int)^5)*B f ≤ Y f := by
    by_cases h : 64*(n:Int)^5 ≤ Y f
    · simp [B,flag,h]
    · simp only [B,flag,h,↓reduceIte,Int.mul_zero]
      dsimp [Y]
      have h (a : Int) : 0 ≤ a^2 := by
        by_cases hp : 0 ≤ a
        · exact Int.pow_nonneg hp
        · simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using Int.mul_nonneg_of_nonpos_of_nonpos (b:=a) (by omega : a ≤ 0) (by omega)
      exact h _
  have hvar := variance_bound n
  change sum X Y ≤ Z*(25*18*(n:Int)*(T:Int)) at hvar
  have h := sum_mono X (fun f _ => hp f)
  rw [sum_mul_left] at h
  have hT := tripleKeys_count (List.finRange n)
  simp only [List.length_finRange] at hT
  change 6*T+3*n^2=n^3+2*n at hT
  have hnn : n ≤ n^2 := by simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_one] using Nat.mul_le_mul_left n hn
  have hle : (T:Int) ≤ ((n^3:Nat):Int) := by omega
  rw [Int.natCast_pow] at hle
  have hz : 0 ≤ Z := Int.natCast_nonneg _
  have hpos : 0 ≤ Z*(25*18*(n:Int)) := Int.mul_nonneg hz (by omega)
  have hmul := Int.mul_le_mul_of_nonneg_left hle hpos
  have hel := Int.le_trans h hvar
  have h' : 64*(n:Int)^5*sum X B ≤ Z*450*(n:Int)^4 := by
    rw [←Int.mul_assoc] at hel
    have he : Z*(25*18*(n:Int))*(n:Int)^3 = Z*450*(n:Int)^4 := by grind only
    rw [he] at hmul
    exact Int.le_trans hel hmul
  have hn4 : 0 < (n:Int)^4 := Int.pow_pos (by omega)
  have hh : (n:Int)^4*(64*((n:Int)*sum X B)) ≤ (n:Int)^4*(450*Z) := by grind only
  have hg := Int.le_of_mul_le_mul_left hh hn4
  change (n:Int)*sum X B ≤ 8*Z
  omega

end Clustered.RandomGraph
