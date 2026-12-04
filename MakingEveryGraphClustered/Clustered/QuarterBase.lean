import Clustered.CutPaths

namespace Clustered.Quarter

def form (X : List α) (K : α → α → Int) (f g : α → Int) : Int :=
  sum₂ X (fun x y => f x * K x y * g y)

def Lower (X : List α) (K : α → α → Int) (E : Int) : Prop :=
  ∀ d : Int, 0 ≤ d → ∀ f : α → Int, (∀ x, -d ≤ f x ∧ f x ≤ d) →
    -(d*d*E) ≤ form X K f f

def signed (G : Graph n) (x y : Fin n) : Int := 1 - 2*Cut.bit (G.edge x y)

def traceCube (X : List α) (K : α → α → Int) : Int :=
  sum X (fun v => form X K (K v) (K v))

theorem signed_symm (G : Graph n) (x y : Fin n) : signed G x y = signed G y x := by
  simp [signed, G.symm x y]

theorem signed_values (G : Graph n) (x y : Fin n) : signed G x y = 1 ∨ signed G x y = -1 := by
  unfold signed
  cases G.edge x y <;> decide

theorem form_symm (X : List α) (K : α → α → Int) (hs : ∀ x y, K x y = K y x)
    (f g : α → Int) : form X K f g = form X K g f := by
  unfold form sum₂
  rw [sum_swap X X]
  apply sum_congr
  intro x _
  apply sum_congr
  intro y _
  rw [hs y x]
  grind

/-- Bilinear expansion used for finite perturbations. -/
theorem form_perturb (X : List α) (K : α → α → Int) (hs : ∀ x y, K x y = K y x)
    (f g : α → Int) (m t : Int) :
    form X K (fun x => m*f x-t*g x) (fun x => m*f x-t*g x) =
      m*m*form X K f f - (2*m*t)*form X K f g + t*t*form X K g g := by
  have hm := form_symm X K hs g f
  calc
    _ = sum₂ X (fun x y => m*m*(f x*K x y*f y) - m*t*(f x*K x y*g y) -
          m*t*(g x*K x y*f y) + t*t*(g x*K x y*g y)) := by
      apply sum_congr
      intro x _
      apply sum_congr
      intro y _
      dsimp only
      grind
    _ = _ := by
      unfold form sum₂ at hm ⊢
      simp only [sum_add, sum_sub, sum_mul_left]
      rw [hm]
      grind

end Clustered.Quarter
