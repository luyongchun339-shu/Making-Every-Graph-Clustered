import Clustered.RandomUnion

/-! Sharpness obtained inside the actual fair-edge probability space. The
union bound discards partitions with abnormally low editing cost. The
first-moment estimate for P₃ suffices to retain at least one witness. -/
namespace Clustered.RandomGraph
open Cut

theorem total_paths_upper (n : Nat) :
    16*sum (space n) (fun f => ((graph f).paths:Int)) ≤ ((space n).length:Int)*(n:Int)^3 := by
  have hp := paths_expectation n
  have hT := tripleKeys_count (List.finRange n)
  simp only [List.length_finRange] at hT
  have hbig : 2*n ≤ 3*n^2 := by
    have h : n ≤ n^2 := by
      cases n with
      | zero => decide
      | succ n => simpa only [Nat.mul_one,Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using Nat.mul_le_mul_left (n+1) (show 1≤n+1 by omega)
    omega
  have h : 6*(tripleKeys (List.finRange n)).length ≤ n^3 := by omega
  have hi : ((6*(tripleKeys (List.finRange n)).length : Nat):Int) ≤ ((n^3:Nat):Int) := by omega
  simp only [Int.natCast_mul,Int.natCast_pow] at hi
  have hm := Int.mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg (space n).length)
  have he (x y : Int) : x*(6*y) = 2*(x*(3*y)) := by grind
  change ((space n).length:Int)*(6*((tripleKeys (List.finRange n)).length:Int)) ≤ _ at hm
  rw [he,←hp] at hm
  omega

theorem witnesses (n q S : Nat) (hn : 0 < n)
    (hM : (edges n).length = 2*(q+1)*(2*(q+1)*S))
    (hS : 2*(q+2)*n^n ≤ 2^S) :
    ∃ f ∈ space n, q*(2*(q+1)*S) < (graph f).tau ∧
      16*(q+1)*(graph f).paths ≤ (q+2)*n^3 := by
  let X := space n
  let C := q*(2*(q+1)*S)
  let m := (q:Int)+1
  let N := (n:Int)^3
  let Z := (X.length:Int)
  let B := fun f : Key n → Bool => flag ((graph f).tau ≤ C)
  have hb := union_tail n q S hM
  change 2^S * sum X B ≤ (n:Int)^n * Z at hb
  have hi : ((2*(q+2)*n^n:Nat):Int) ≤ ((2^S:Nat):Int) := by omega
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow] at hi
  have hB : 0 ≤ sum X B := sum_nonneg X (fun f _ => flag_nonneg _)
  have hbudget := Int.le_trans (Int.mul_le_mul_of_nonneg_right hi hB) hb
  have hnp : 0 < (n:Int)^n := Int.pow_pos (by omega)
  have herr : 2*(m+1)*sum X B ≤ Z := by
    apply Int.le_of_mul_le_mul_left (a := (n:Int)^n)
    · dsimp [m]
      grind only
    · exact hnp
  have hz : 0 < Z := by
    dsimp [Z,X,space]
    rw [samples_length]
    exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  have hN : 0 < N := Int.pow_pos (by omega)
  have hm : 0 ≤ m := by dsimp [m]; omega
  apply Classical.byContradiction
  intro hx
  have hpoint (f : Key n → Bool) (hf : f ∈ X) :
      ((m+1)*N)*(1-B f) ≤ (16*m)*((graph f).paths:Int) := by
    by_cases he : (graph f).tau ≤ C
    · simp only [B,flag,he,↓reduceIte,Int.sub_self,Int.mul_zero]
      exact Int.mul_nonneg (Int.mul_nonneg (by decide) hm) (Int.natCast_nonneg _)
    · have hs : ¬ 16*(q+1)*(graph f).paths ≤ (q+2)*n^3 := fun h => hx ⟨f,hf,by omega,h⟩
      have hcast : (((q+2)*n^3:Nat):Int) ≤ ((16*(q+1)*(graph f).paths:Nat):Int) := by omega
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow] at hcast
      simp only [B,flag,he,↓reduceIte,Int.sub_zero,Int.mul_one]
      dsimp [m,N]
      grind only
  have ht := sum_mono X hpoint
  rw [sum_mul_left,sum_mul_left,sum_sub,sum_const,Int.mul_one] at ht
  have hu := total_paths_upper n
  change 16*sum X _ ≤ Z*N at hu
  have hu' := Int.mul_le_mul_of_nonneg_left hu hm
  have hnorm : (16*m)*sum X (fun f => ((graph f).paths:Int)) = m*(16*sum X (fun f => ((graph f).paths:Int))) := by grind only
  rw [hnorm] at ht
  have he := Int.le_trans ht hu'
  change ((m+1)*N)*(Z-sum X B) ≤ m*(Z*N) at he
  have lower : N*Z ≤ N*((m+1)*sum X B) := by grind only
  have h' := Int.le_of_mul_le_mul_left lower hN
  rw [Int.mul_assoc] at herr
  omega

private theorem pow_two_sq (a : Nat) : (a+4)^2 ≤ 2^(a+4) := by
  induction a with
  | zero => decide
  | succ a ih =>
    have hh := Nat.mul_le_mul_left 2 ih
    have h₀ := Nat.zero_le (a*a)
    change (a+1+4)^2 ≤ 2^((a+4)+1)
    rw [Nat.pow_succ 2 (a+4), Nat.mul_comm (2^(a+4)) 2]
    have poly : (a+1+4)^2 + a*a + 6*a+7 = 2*(a+4)^2 := by grind only
    omega

/-- The chosen orders make the finite union bound small. There is no
asymptotic numerical premise in the witness theorem below. -/
theorem choose_order (q : Nat) :
    ∃ n S : Nat, q+1 ≤ n ∧ 0 < n ∧
      (edges n).length = 2*(q+1)*(2*(q+1)*S) ∧ 2*(q+2)*n^n ≤ 2^S := by
  let D := 2*(q+1)
  let K := 2*D*D
  let J := 4*(q+2)*K+4
  let n := K*(2*J)
  let S := 2*J*(n-1)
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hK : 2 ≤ K := by dsimp [K,D]; grind only
  have hJ : 4 ≤ J := by dsimp [J]; omega
  have hn : 2 ≤ n := by
    have hh := Nat.mul_le_mul hK (show 2 ≤ 2*J by omega)
    dsimp [n]; omega
  have hq : q+1 ≤ n := by
    have hh : D ≤ K := by
      have h := Nat.mul_le_mul_left (2*D) hD
      dsimp [K]; omega
    have hh' := Nat.mul_le_mul_left K (show 1 ≤ 2*J by omega)
    dsimp [n,D] at *; omega
  have hM := pairVisits_formula (List.finRange n)
  simp only [List.length_finRange] at hM
  have hlen : n = (n-1)+1 := by omega
  have he : 2*(D*(D*S))+n = n^2 := by
    have hh : 2*(D*(D*S)) = n*(n-1) := by dsimp [S,n,K]; grind only
    rw [hh]; grind only
  have hs' : J*n ≤ S := by
    have hh := Nat.mul_le_mul_left J (show n ≤ 2*(n-1) by omega)
    dsimp [S]; grind only
  have hs : 2*(q+2)*n ≤ 2^J := by
    have hjj : J^2 ≤ 2^J := pow_two_sq _
    have h := Nat.mul_le_mul_right J (show 4*(q+2)*K ≤ J by dsimp [J]; omega)
    have eq : 2*(q+2)*n = (4*(q+2)*K)*J := by dsimp [n]; grind only
    rw [eq]; exact Nat.le_trans h (by simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using hjj)
  have hh := Nat.pow_le_pow_left hs n
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hs'
  have ht : 2*(q+2) ≤ (2*(q+2))^n := by
    have hh := Nat.pow_le_pow_right (n := 2*(q+2)) (by omega) (show 1 ≤ n by omega)
    simpa using hh
  refine ⟨n,S,hq,by omega,?_,?_⟩
  · rw [edges,keys_count]
    change _ = D*(D*S)
    omega
  · rw [Nat.mul_pow,←Nat.pow_mul] at hh
    exact Nat.le_trans (Nat.mul_le_mul_right (n^n) ht) (Nat.le_trans hh hpow)

private theorem sharp_arith (a b n q t p S : Nat) (hab : a < b) (hq : 12*(b+1) ≤ q)
    (hn : q+1 ≤ n) (hc : q*(2*(q+1)*S) < t)
    (hM : 2*(2*(q+1)*(2*(q+1)*S))+n = n^2)
    (hp : 16*(q+1)*p ≤ (q+2)*n^3) : a*(n*p) < b*t^2 := by
  let m := q+1
  have hm : 2 ≤ m := by dsimp [m]; omega
  have htemp := Nat.mul_le_mul_left (4*m) (Nat.le_of_lt hc)
  have hedge := congrArg (fun z => q*z) hM
  try dsimp only at hedge
  have hn₂ := Nat.mul_le_mul_right n (show q ≤ n by omega)
  have hl : (m-2)*n^2 ≤ 4*m*t := by
    have hh : q = (m-2)+1 := by dsimp [m]; omega
    have htotal : 4*m*(q*(2*(q+1)*S))+q*n = q*n^2 := by
      rw [←hedge]; dsimp [m]; grind only
    have htotal2 : (m-2)*n^2+n^2=q*n^2 := by
      calc _ = ((m-2)+1)*n^2 := by simp [Nat.add_mul]
           _ = _ := by rw [←hh]
    have hqn : q*n ≤ n^2 := by simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using hn₂
    omega
  have hl₂ := Nat.pow_le_pow_left hl 2
  have hp' := Nat.mul_le_mul_left (a*n*m) hp
  have hgap : a*m*(m+1) < b*(m-2)^2 := by
    let z := m-2
    have e : m = z+2 := by dsimp [z]; omega
    have large : 6*b+1 ≤ z := by dsimp [z,m]; omega
    have h₁ := Nat.mul_le_mul_right ((z+2)*(z+3)) (show a+1 ≤ b by omega)
    have h₂ := Nat.mul_le_mul_right z large
    have id₁ : (a+1)*((z+2)*(z+3)) = a*(z+2)*(z+3)+(z*z+5*z+6) := by grind only
    have id₂ : b*((z+2)*(z+3)) = b*z^2+5*(b*z)+6*b := by grind only
    have id₃ : (6*b+1)*z = 6*(b*z)+z := by grind only
    rw [id₁,id₂] at h₁
    rw [id₃] at h₂
    change a*m*(m+1) < b*z^2
    rw [e]
    change a*(z+2)*(z+3) < b*z^2
    omega
  have hn' : 0 < n^4 := Nat.pow_pos (by omega)
  have hprod := Nat.mul_lt_mul_of_pos_right hgap hn'
  have hmul := Nat.mul_le_mul_left b hl₂
  change 16*m*p ≤ (m+1)*n^3 at hp
  have hh : (16*m*m)*(a*(n*p)) < (16*m*m)*(b*t^2) := by grind only
  exact Nat.lt_of_mul_lt_mul_left hh

theorem random_best_constant (a b : Nat) (hab : a < b) :
    ∃ (n : Nat) (f : Key n → Bool), f ∈ space n ∧
      a*(n*(graph f).paths) < b*(graph f).tau^2 := by
  let q := 12*(b+1)
  obtain ⟨n,S,hn,hn',hM,hS⟩ := choose_order q
  obtain ⟨f,hf,hc,hp⟩ := witnesses n q S hn' hM hS
  have h := pairVisits_formula (List.finRange n)
  simp only [List.length_finRange, ← keys_count] at h
  change 2*(edges n).length+n=n^2 at h
  rw [hM] at h
  exact ⟨n,f,hf,sharp_arith _ _ _ _ _ _ _ hab (Nat.le_refl _) hn hc h hp⟩

end Clustered.RandomGraph
