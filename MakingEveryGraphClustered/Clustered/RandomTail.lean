import Clustered.RandomBinomial

/-! A discrete exponential-moment tail bound. The moment parameter is
rational and every inequality is cleared of denominators. This yields
exponential decay for each partition at any fixed relative tolerance. -/
namespace Clustered.RandomGraph

theorem pow_mono {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) (t : Nat) : a^t ≤ b^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [Int.pow_succ]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih ha)
      (Int.mul_le_mul_of_nonneg_left hab (Int.pow_nonneg (Int.le_trans ha hab)))

theorem pow_product (a b : Int) (m : Nat) : (a*b)^m = a^m*b^m := by
  induction m with
  | zero => simp
  | succ i ih => simp only [Int.pow_succ,ih]; grind only

theorem power_power (a : Int) (m t : Nat) : (a^m)^t = a^(m*t) := by
  induction t with
  | zero => simp
  | succ i ih => rw [Int.pow_succ,ih,Nat.mul_succ,Int.pow_add]

private theorem bernoulli_down (a : Int) (ha : 1 ≤ a) (m : Nat) :
    (a-(m:Int))*a^m ≤ a*(a-1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := Int.mul_le_mul_of_nonneg_right ih (by omega : 0 ≤ a-1)
    have hpos := Int.mul_nonneg (Int.natCast_nonneg m) (Int.pow_nonneg (show 0 ≤ a by omega) (m:=m))
    simp only [Int.pow_succ,Int.natCast_add,Int.natCast_one]
    grind only

private theorem bernoulli_up (a : Int) (ha : 0 ≤ a) (m : Nat) :
    (a+(m:Int))*a^m ≤ a*(a+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := Int.mul_le_mul_of_nonneg_right ih (by omega : 0 ≤ a+1)
    have hpos := Int.mul_nonneg (Int.natCast_nonneg m) (Int.pow_nonneg ha (m:=m))
    simp only [Int.pow_succ,Int.natCast_add,Int.natCast_one]
    grind only

/-- For M=2(q+1) edges, q or fewer errors give the stated single-block
exponential weight. Raising it to 2(q+1) beats its mean weight by 2. -/
theorem block_boost (q : Nat) :
    let D := 2*(q+1)
    let d := (D:Int)
    let A := d^D
    let B := (d+1)^(q+2)*(d-1)^q
    2*A^D ≤ B^D := by
  let D := 2*(q+1)
  let d := (D:Int)
  let A := d^D
  let B := (d+1)^(q+2)*(d-1)^q
  change 2*A^D ≤ B^D
  have hd : 1 ≤ d := by dsimp [D,d]; omega
  have hd2 : 1 ≤ d*d := Int.le_trans (by simpa using hd) (Int.mul_le_mul_of_nonneg_left hd (by omega : 0 ≤ d))
  have h := bernoulli_down (d*d) hd2 q
  have eq (a : Int) : (a*a)^q = a^(2*q) := by rw [pow_product,←Int.pow_add]; congr 1; omega
  have eqB : B = (d+1)*(d+1)*(d*d-1)^q := by
    have h' : (d*d-1)^q = (d+1)^q*(d-1)^q := by rw [←pow_product]; congr 1; grind only
    dsimp [B]
    rw [h']
    simp only [Int.pow_succ]
    grind only
  have eqA : A = (d*d)*(d*d)^q := by
    change d^(2*(q+1)) = _
    rw [Nat.mul_add,Nat.mul_one,Int.pow_add,eq]
    grind only
  have hbase : d^3 ≤ (d+1)*(d*d-q) := by
    have hp := Int.mul_nonneg (a := (q:Int)) (b := (q:Int)) (by omega) (by omega)
    dsimp [d,D]
    try simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_one]
    grind only
  have hpow := Int.pow_nonneg (show 0 ≤ d*d by omega) (m:=q)
  have h1 := Int.mul_le_mul_of_nonneg_right hbase hpow
  have h2 := Int.mul_le_mul_of_nonneg_left h (by omega : 0 ≤ d+1)
  have h3 : (d*d)*(d*(d*d)^q) ≤ (d*d)*((d+1)*(d*d-1)^q) := by grind only
  have h4 := Int.le_of_mul_le_mul_left h3 (by omega)
  have h5 := Int.mul_le_mul_of_nonneg_left h4 (show 0 ≤ d*(d+1) from
    Int.mul_nonneg (by omega) (by omega))
  have hstep : (d+1)*A ≤ d*B := by rw [eqA,eqB]; grind only
  have hA : 0 ≤ A := Int.pow_nonneg (by omega)
  have h' := pow_mono (Int.mul_nonneg (by omega : 0 ≤ d+1) hA) hstep D
  have hdpos : 0 < d^D := Int.pow_pos (by omega)
  have hup := bernoulli_up d (by omega) D
  change (d+d)*d^D ≤ d*(d+1)^D at hup
  have huh : d*(2*d^D) ≤ d*(d+1)^D := by grind only
  have hh := Int.le_of_mul_le_mul_left huh (by omega)
  have hm := Int.mul_le_mul_of_nonneg_right hh (Int.pow_nonneg hA (m:=D))
  rw [pow_product,pow_product] at h'
  apply Int.le_of_mul_le_mul_left (a := d^D)
  · grind only
  · exact hdpos

/-- A sample with at most q h errors on 2(q+1)h pairs contributes at
least the block weight to the probability generating function. -/
theorem weight_bad (q S c : Nat)
    (hc : c ≤ q * (2*(q+1)*S)) :
    let D := 2*(q+1)
    let M := D*(D*S)
    let d := (D:Int)
    2^S*d^M ≤ (d+1)^(M-c)*(d-1)^c := by
  let D := 2*(q+1)
  let h := D*S
  let M := D*h
  let d := (D:Int)
  let u := d+1
  let v := d-1
  change 2^S*d^M ≤ u^(M-c)*v^c
  have hv : 0 ≤ v := by dsimp [v,d,D]; omega
  have hu : 0 ≤ u := by dsimp [u,v,d,D]; omega
  have hc' : c ≤ q*h := hc
  have heM : M = (q+2)*h + q*h := by dsimp [M,D]; grind only
  have hsum : M-c = (q+2)*h + (q*h-c) := by omega
  have hraise := pow_mono hv (by dsimp [u,v]; omega : v ≤ u) (q*h-c)
  have hmaj := Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul_of_nonneg_right hraise (Int.pow_nonneg hv (m:=c)))
    (Int.pow_nonneg hu (m:=(q+2)*h))
  have hs : q*h-c+c=q*h := by omega
  rw [←Int.pow_add,hs] at hmaj
  have htarget : u^((q+2)*h)*v^(q*h) ≤ u^(M-c)*v^c := by rw [hsum,Int.pow_add]; grind only
  apply Int.le_trans _ htarget
  have hb := block_boost q
  change 2*(d^D)^D ≤ (u^(q+2)*v^q)^D at hb
  have hh := pow_mono (Int.mul_nonneg (by decide : 0 ≤ (2:Int))
    (Int.pow_nonneg (Int.pow_nonneg (by dsimp [d]; omega : 0 ≤ d)))) hb S
  rw [pow_product] at hh
  simp only [power_power,pow_product] at hh
  simpa only [M,h,Nat.mul_assoc] using hh

end Clustered.RandomGraph
