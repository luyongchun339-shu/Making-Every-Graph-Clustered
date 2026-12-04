import Clustered.PaperIdentity
import Mathlib.Tactic

noncomputable section
namespace ClusterAnalysis.FiniteWeights
open Clustered

/-- Opposite-pair changes under one operation, summed over the three pivots. -/
def opTotal (G : Graph n) (b : Partition n) (op : Op) (x y z : Fin n) : Int :=
  pairChange G.edge b op x y z + pairChange G.edge b op y z x + pairChange G.edge b op z x y

def tripleTarget (G : Graph n) (b : Partition n) (x y z : Fin n) : Int :=
  let D := pairError G.edge b
  4*p3 G.edge x y z - 2*(D x y*D x z+D y z*D y x+D z x*D z y)

/-- The requirement in the closing remark, on the same four executable
operations and actual graphs as the finite local-search algorithm. -/
def Valid (a b c d : ℝ) : Prop :=
  ∀ (n : ℕ) (G : Graph n) (P : Partition n) (x y z : Fin n), x≠y → y≠z → z≠x →
    a*opTotal G P .newBlock x y z + b*opTotal G P .join x y z +
      c*opTotal G P .split x y z + d*opTotal G P .single x y z = tripleTarget G P x y z

private def three (p q r : Bool) : Graph 3 where
  edge x y := if x=y then false else if x=0 ∨ y=0 then (if x=1 ∨ y=1 then p else q) else r
  loopless x := by simp
  symm x y := by simp [eq_comm (a:=x) (b:=y),or_comm]

/-- The four configurations give the paper's weight-four, weight-one-two
and pair of mixed equations. -/
theorem necessary_equations (a b c d : ℝ) (h : Valid a b c d) :
    3*d=6 ∧ a+b=2 ∧ a+c=2 ∧ a+2*b+c=4 := by
  let mixed : Partition 3 := fun x => if x=2 then 1 else 0
  have t₁ := h 3 (three false false false) (fun _ => 0) 0 1 2 (by decide) (by decide) (by decide)
  have t₂ := h 3 (three true true false) Fin.val 0 1 2 (by decide) (by decide) (by decide)
  have t₃ := h 3 (three false true false) mixed 0 1 2 (by decide) (by decide) (by decide)
  have t₄ := h 3 (three true true false) mixed 0 1 2 (by decide) (by decide) (by decide)
  change a*↑(0:Int)+b*↑(0:Int)+c*↑(0:Int)+d*↑(-3:Int)=↑(-6:Int) at t₁
  change a*↑(1:Int)+b*↑(1:Int)+c*↑(0:Int)+d*↑(0:Int)=↑(2:Int) at t₂
  change a*↑(-1:Int)+b*↑(0:Int)+c*↑(-1:Int)+d*↑(0:Int)=↑(-2:Int) at t₃
  change a*↑(1:Int)+b*↑(2:Int)+c*↑(1:Int)+d*↑(0:Int)=↑(4:Int) at t₄
  norm_num at t₁ t₂ t₃ t₄
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem valid_iff (a b c d : ℝ) : Valid a b c d ↔ a=1 ∧ b=1 ∧ c=1 ∧ d=2 := by
  constructor
  · intro h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := necessary_equations a b c d h
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩ n G P x y z hxy hyz hzx
    have h := localAccounting G.edge P G.symm G.loopless x y z
    simp only [diagonalError,hxy,hyz,hzx,↓reduceIte,add_zero,mul_zero,weightedChange] at h
    unfold tripleTarget opTotal
    norm_cast
    linarith

end ClusterAnalysis.FiniteWeights
