import Clustered.Global

/-! Finite cut-discrepancy estimates for comparison with a half-density
block model. Counts and errors are scaled by 2 to use only integers. -/

namespace Clustered.Cut
open Clustered

def bit (b : Bool) : Int := if b then 1 else 0

@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl

def rect (xs : List α) (K : α → α → Int) (s t : α → Bool) : Int :=
  sum₂ xs (fun x y => if s x && t y then K x y else 0)

def Close (xs : List α) (K : α → α → Int) (e : Int) : Prop :=
  ∀ s t, -e ≤ rect xs K s t ∧ rect xs K s t ≤ e

def cell [DecidableEq β] (b : α → β) (x y : α) : Int := bit (decide (b x = b y))

theorem sum_bounds (xs : List α) (f : α → Int) (c : Int)
    (h : ∀ x ∈ xs, -c ≤ f x ∧ f x ≤ c) :
    -((xs.length : Int) * c) ≤ sum xs f ∧ sum xs f ≤ (xs.length : Int) * c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem sum_mono (xs : List α) {f g : α → Int} (h : ∀ x ∈ xs, f x ≤ g x) :
    sum xs f ≤ sum xs g := by
  have hh := sum_nonneg xs (f := fun x => g x - f x) (fun x hx => by have := h x hx; omega)
  rw [sum_sub] at hh
  omega

theorem sum₂_bounds (xs : List α) (f : α → α → Int) (c : Int)
    (h : ∀ x y, -c ≤ f x y ∧ f x y ≤ c) :
    -((xs.length : Int) * ((xs.length : Int) * c)) ≤ sum₂ xs f ∧
      sum₂ xs f ≤ (xs.length : Int) * ((xs.length : Int) * c) :=
  sum_bounds xs _ _ (fun x _ => sum_bounds xs _ _ (fun y _ => h x y))

theorem sum₃_lin (xs : List α) (f g h : α → α → α → Int) :
    sum₃ xs (fun x y z => f x y z + g x y z + h x y z) =
      sum₃ xs f + sum₃ xs g + sum₃ xs h := by
  simp only [sum₃, sum₂, sum_add]

/-- Rectangular cut bounds extend to weights that are sums of two indicators. -/
theorem twoLayers (xs : List α) (K : α → α → Int) (e : Int) (hc : Close xs K e)
    (s₁ s₂ t₁ t₂ : α → Bool) :
    -(4*e) ≤ sum₂ xs (fun x y => K x y * (bit (s₁ x) + bit (s₂ x)) * (bit (t₁ y) + bit (t₂ y))) ∧
    sum₂ xs (fun x y => K x y * (bit (s₁ x) + bit (s₂ x)) * (bit (t₁ y) + bit (t₂ y))) ≤ 4*e := by
  have hh : sum₂ xs (fun x y => K x y * (bit (s₁ x) + bit (s₂ x)) * (bit (t₁ y) + bit (t₂ y))) =
      rect xs K s₁ t₁ + rect xs K s₁ t₂ + rect xs K s₂ t₁ + rect xs K s₂ t₂ := by
    unfold rect sum₂
    simp only [← sum_add]
    apply sum_congr
    intro x _
    apply sum_congr
    intro y _
    cases s₁ x <;> cases s₂ x <;> cases t₁ y <;> cases t₂ y <;> simp [bit] <;> omega
  rw [hh]
  have := hc s₁ t₁
  have := hc s₁ t₂
  have := hc s₂ t₁
  have := hc s₂ t₂
  omega

/-- A doubled graph kernel or half-block kernel takes values in {0,1,2}. -/
structure Layers (α : Type) where
  first : α → α → Bool
  second : α → α → Bool

def Layers.val (L : Layers α) (x y : α) := bit (L.first x y) + bit (L.second x y)

def Layers.compl (L : Layers α) : Layers α :=
  ⟨fun x y => !(L.first x y), fun x y => !(L.second x y)⟩

@[simp] theorem Layers.compl_val (L : Layers α) (x y : α) :
    L.compl.val x y = 2 - L.val x y := by
  simp only [Layers.val, Layers.compl]
  cases L.first x y <;> cases L.second x y <;> decide

def graphLayers (G : Graph n) : Layers (Fin n) := ⟨G.edge, G.edge⟩

def modelLayers [DecidableEq β] (b : α → β) : Layers α :=
  ⟨fun x y => decide (b x = b y), fun _ _ => false⟩

theorem model_val [DecidableEq β] (b : α → β) (x y : α) :
    (modelLayers b).val x y = cell b x y := by simp [modelLayers, Layers.val, cell]

theorem graph_val (G : Graph n) (x y : Fin n) :
    (graphLayers G).val x y = 2 * bit (G.edge x y) := by simp [graphLayers, Layers.val]; omega

def pathSum (xs : List α) (L : Layers α) : Int :=
  sum₃ xs (fun x y z => L.val x y * L.val x z * L.compl.val y z)

/-- Telescoping on the three factors costs at most 12 |V| e. The estimates use
a single cut bound and are valid for arbitrary symmetric two-layer kernels. -/
theorem path_cut (xs : List α) (A B : Layers α)
    (e : Int) (hc : Close xs (fun x y => A.val x y - B.val x y) e) :
    -(12 * (xs.length : Int) * e) ≤ pathSum xs A - pathSum xs B ∧
      pathSum xs A - pathSum xs B ≤ 12 * (xs.length : Int) * e := by
  let K := fun x y => A.val x y - B.val x y
  let f := fun x y z => K x y * A.val x z * A.compl.val y z
  let g := fun x y z => K x z * B.val x y * A.compl.val y z
  let h := fun x y z => K y z * B.val x y * B.val x z
  have hTel : pathSum xs A - pathSum xs B = sum₃ xs f + sum₃ xs g - sum₃ xs h := by
    simp only [pathSum, sum₃, sum₂, ← sum_sub, ← sum_add]
    apply sum_congr
    intro x _
    apply sum_congr
    intro y _
    apply sum_congr
    intro z _
    simp only [f, g, h, K, Layers.compl_val]
    grind
  have hf (z : α) : -(4*e) ≤ sum₂ xs (fun x y => f x y z) ∧ sum₂ xs (fun x y => f x y z) ≤ 4*e :=
    twoLayers xs K e hc (fun x => A.first x z) (fun x => A.second x z)
      (fun y => A.compl.first y z) (fun y => A.compl.second y z)
  have hg (y : α) : -(4*e) ≤ sum₂ xs (fun x z => g x y z) ∧ sum₂ xs (fun x z => g x y z) ≤ 4*e :=
    twoLayers xs K e hc (fun x => B.first x y) (fun x => B.second x y)
      (fun z => A.compl.first y z) (fun z => A.compl.second y z)
  have hh (x : α) : -(4*e) ≤ sum₂ xs (h x) ∧ sum₂ xs (h x) ≤ 4*e :=
    twoLayers xs K e hc (B.first x) (B.second x) (B.first x) (B.second x)
  have rf : sum₃ xs (fun z x y => f x y z) = sum₃ xs f := sum₃_rotate xs f
  have rg : sum₃ xs (fun y x z => g x y z) = sum₃ xs g :=
    sum_swap xs xs (fun y x => sum xs (g x y))
  have bf := sum_bounds xs _ _ (fun z _ => hf z)
  have bg := sum_bounds xs _ _ (fun y _ => hg y)
  have bh := sum_bounds xs _ _ (fun x _ => hh x)
  change _ ≤ sum₃ xs (fun z x y => f x y z) ∧ sum₃ xs (fun z x y => f x y z) ≤ _ at bf
  change _ ≤ sum₃ xs (fun y x z => g x y z) ∧ sum₃ xs (fun y x z => g x y z) ≤ _ at bg
  change _ ≤ sum₃ xs h ∧ sum₃ xs h ≤ _ at bh
  rw [rf] at bf
  rw [rg] at bg
  rw [hTel]
  have hs : 12 * (xs.length : Int) * e = 3 * ((xs.length : Int) * (4*e)) := by grind
  rw [hs]
  omega

end Clustered.Cut
