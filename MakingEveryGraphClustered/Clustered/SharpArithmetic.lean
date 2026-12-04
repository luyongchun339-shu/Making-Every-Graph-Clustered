import Std

/-! Integer estimates used to pass from an explicit family to sharpness for
every rational constant below one. -/
namespace Clustered

theorem sharp_ratio_arithmetic (a b r t p : Int)
    (ha : 0 ≤ a) (hab : a < b) (hr : 12 * (b+1) ≤ r)
    (ht : r^4 ≤ 4*t + (2*r+3)*r^2) (hp : 16*p ≤ r^6) :
    a * (r^2*p) < b*t^2 := by
  have hb : 0 < b := by omega
  have hrpos : 0 < r := by omega
  have hr₂ : 0 < r*r := Int.mul_pos hrpos hrpos
  have hr₄ : 0 < r^4 := Int.pow_pos hrpos
  have hr₆ : 0 < r^6 := Int.pow_pos hrpos
  have e₁ := Int.mul_nonneg (show 0 ≤ r - 12*(b+1) by omega) (Int.le_of_lt hrpos)
  have e₂ := Int.mul_nonneg (show 0 ≤ r-1 by omega) (Int.le_of_lt hb)
  have he : 2*b*(2*r+3) < r^2 := by grind
  have e₃ := Int.mul_pos (show 0 < r^2 - 2*b*(2*r+3) by omega) hr₆
  have e₄ := Int.mul_nonneg (show 0 ≤ b-a-1 by omega) (Int.le_of_lt (Int.mul_pos hr₄ hr₄))
  have e₅ := Int.mul_nonneg (show 0 ≤ 4*t + (2*r+3)*r^2 - r^4 by omega)
    (Int.le_of_lt (Int.mul_pos (show 0 < 2*b by omega) hr₄))
  have hsquare : 0 ≤ (4*t-r^4)*(4*t-r^4) := by
    by_cases h : 0 ≤ 4*t-r^4
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have e₆ := Int.mul_nonneg (Int.le_of_lt hb) hsquare
  have e₇ := Int.mul_nonneg (show 0 ≤ r^6-16*p by omega)
    (Int.mul_nonneg ha (Int.le_of_lt hr₂))
  grind only

theorem two_power_large (k : Nat) : k+1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

end Clustered
