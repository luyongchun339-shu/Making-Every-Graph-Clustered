import Clustered.QuarterRounding
import Clustered.Converse

/-! When the editing distance is asymptotic to n²/4, the signed degrees
have vanishing normalized mean square. The proof uses perturbations of the
constant vector in the signs of the row sums. -/
namespace Clustered.Quarter

private def sign (x : Int) : Int := if x < 0 then -1 else 1
private def rowAbs (G : Graph n) : Int :=
  sum (List.finRange n) (fun v => let r := sum (List.finRange n) (signed G v); sign r * r)

private theorem signs (x : Int) : sign x = -1 ∨ sign x = 1 := by
  unfold sign; split <;> simp

private theorem signedAbs (x : Int) : 0 ≤ sign x * x := by
  unfold sign; split <;> simp_all <;> omega

private theorem row_perturbation (G : Graph n) (m : Nat) :
    2*(m:Int)*rowAbs G ≤ (n:Int)^2 + ((m:Int)^2+5*((m:Int)+1)^2)*((n:Int)^2-4*(G.tau:Int)) := by
  let X := List.finRange n
  let K := signed G
  let s := fun v => sign (sum X (K v))
  let A := (n:Int)^2-4*(G.tau:Int)
  have hm : 0 ≤ (m:Int) := by omega
  have hc : form X K s (fun _ => 1) = rowAbs G := by
    simp only [form,sum₂,Int.mul_one,sum_mul_left]
    rfl
  have hcross := (form_symm X K (signed_symm G) (fun _ => 1) s).trans hc
  have hbound := Cut.sum₂_bounds X (fun x y => s x*K x y*s y) 1
    (fun x y => by
      have hx := signs (sum X (K x)); have hy := signs (sum X (K y))
      change s x = -1 ∨ s x = 1 at hx
      change s y = -1 ∨ s y = 1 at hy
      have he := signed_values G x y
      change K x y = 1 ∨ K x y = -1 at he
      rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases he with he|he <;> simp [hx,hy,he])
  have hB : form X K s s ≤ (n:Int)^2 := by
    simpa [form,X,Int.pow_succ] using hbound.2
  have hcon := full_total_bounds G
  have hconst : form X K (fun _ => 1) (fun _ => 1) ≤ A := hcon.2
  have hml := Int.mul_le_mul_of_nonneg_left hconst (Int.mul_nonneg hm hm)
  have hlow := max_density_lower G ((m:Int)+1) (by omega) (fun x => (m:Int)-s x)
    (fun x => by
      have hs := signs (sum X (K x)); change s x = -1 ∨ s x = 1 at hs
      omega)
  change -(_*_* (5*A)) ≤ form X K _ _ at hlow
  have ex := form_perturb X K (signed_symm G) (fun _ => 1) s (m:Int) 1
  simp only [Int.mul_one,Int.one_mul,hcross] at ex
  rw [ex] at hlow
  change 2*(m:Int)*rowAbs G ≤ (n:Int)^2 + _*A
  grind only

private theorem abs_small (G : (n : Nat) → Graph n)
    (h : Cut.Small 2 (fun n => (n:Int)^2 - 4*((G n).tau:Int))) :
    Cut.Small 2 (fun n => rowAbs (G n)) := by
  intro m
  let r := m^2+5*(m+1)^2
  obtain ⟨N,hN⟩ := h r
  refine ⟨N,fun n hn => ?_⟩
  have ha := (hN n hn).2
  have hb := row_perturbation (G n) m
  have hr : (r:Int) = (m:Int)^2+5*((m:Int)+1)^2 := by simp [r]
  rw [hr] at ha
  have hc : 0 ≤ rowAbs (G n) := sum_nonneg _ (fun x _ => signedAbs _)
  have hm : 0 ≤ (m:Int) := by omega
  have hd := Int.mul_nonneg hm hc
  have hp : 0 ≤ (n:Int)^2 := Int.pow_nonneg (by omega)
  have he : 2*(m:Int)*rowAbs (G n) = 2*((m:Int)*rowAbs (G n)) := by grind
  rw [he] at hb
  dsimp only at ha ⊢
  omega

theorem rows_small (G : (n : Nat) → Graph n)
    (h : Cut.Small 2 (fun n => (n:Int)^2 - 4*((G n).tau:Int))) :
    Cut.Small 3 (fun n => sum (List.finRange n) (fun v => sum (List.finRange n) (signed (G n) v)^2)) := by
  apply (abs_small G h).raise.dominate 0
  intro n _
  let X := List.finRange n
  let r := fun v => sum X (signed (G n) v)
  have hnon : 0 ≤ sum X (fun v => r v ^ 2) := sum_nonneg _ (fun x _ => by
    have hh := signedAbs (r x); by_cases he : 0 ≤ r x
    · exact Int.pow_nonneg he
    · have hh := Int.mul_nonneg_of_nonpos_of_nonpos (a := r x) (b := r x) (by omega) (by omega)
      grind)
  have hA : 0 ≤ rowAbs (G n) := sum_nonneg _ (fun _ _ => signedAbs _)
  have hN : 0 ≤ (n:Int) := by omega
  have hm := Int.mul_nonneg hN hA
  change -((n:Int)*rowAbs (G n)) ≤ sum X (fun x => r x ^ 2) ∧ _
  refine ⟨by omega,?_⟩
  change sum X (fun x => r x ^ 2) ≤ (n:Int)*sum X (fun x => sign (r x)*r x)
  rw [← sum_mul_left]
  apply Cut.sum_mono
  intro x _
  have hb := Cut.sum_bounds X (signed (G n) x) 1 (fun y _ => by
    rcases signed_values (G n) x y with hy|hy <;> simp [hy])
  simp only [X,List.length_finRange, Int.mul_one] at hb
  change -(n:Int) ≤ r x ∧ r x ≤ n at hb
  by_cases hl : r x < 0
  · have h₁ := Int.mul_nonneg (a := (n:Int)+r x) (b := -r x) (by omega) (by omega)
    simp only [sign,if_pos hl]
    grind only
  · have h₁ := Int.mul_nonneg (a := (n:Int)-r x) (b := r x) (by omega) (by omega)
    simp only [sign,if_neg hl]
    grind only

end Clustered.Quarter
