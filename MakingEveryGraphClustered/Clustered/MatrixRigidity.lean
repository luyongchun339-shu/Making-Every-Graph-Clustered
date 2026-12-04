import Clustered.Cut

/-! Stages 2 and 3 of the graphon rigidity argument on a finite weighted
probability space with rational data. A matrix entry `M x y` represents
the probability `M x y / scale`. The atom weights need not be equal.
The later lemmas derive the Stage 1 codegree bounds from regularity,
copositivity and the path-density equality. -/
namespace Clustered.MatrixRigidity

structure Kernel (α : Type) where
  atoms : List α
  nodup : atoms.Nodup
  covers : ∀ x, x ∈ atoms
  w : α → Int
  positive : ∀ x, 0 < w x
  scale : Int
  scale_pos : 0 < scale
  M : α → α → Int
  symm : ∀ x y, M x y = M y x
  nonneg : ∀ x y, 0 ≤ M x y
  bounded : ∀ x y, M x y ≤ scale

def Kernel.integral (K : Kernel α) (f : α → Int) : Int :=
  sum K.atoms (fun i => K.w i * f i)

theorem integral_add (K : Kernel α) (f g : α → Int) :
    K.integral (fun i => f i + g i) = K.integral f + K.integral g := by
  simp only [Kernel.integral, Int.mul_add, sum_add]

theorem integral_sub (K : Kernel α) (f g : α → Int) :
    K.integral (fun i => f i - g i) = K.integral f - K.integral g := by
  simp only [Kernel.integral, Int.mul_sub, sum_sub]

theorem integral_mul (K : Kernel α) (a : Int) (f : α → Int) :
    K.integral (fun i => a * f i) = a * K.integral f := by
  unfold Kernel.integral
  rw [← sum_mul_left]
  apply sum_congr
  intro i _
  grind only

theorem integral_congr (K : Kernel α) {f g : α → Int} (h : ∀ i, f i = g i) :
    K.integral f = K.integral g := by rw [show f = g from funext h]

theorem integral_mono (K : Kernel α) {f g : α → Int} (h : ∀ i, f i ≤ g i) :
    K.integral f ≤ K.integral g := by
  exact Cut.sum_mono _ (fun i _ => Int.mul_le_mul_of_nonneg_left (h i) (Int.le_of_lt (K.positive i)))

theorem zero_of_integral_zero (K : Kernel α) {f : α → Int} (h : ∀ i, 0 ≤ f i)
    (hz : K.integral f ≤ 0) (x : α) : f x = 0 := by
  have hm := le_sum_of_mem K.atoms (f := fun i => K.w i * f i)
    (fun i _ => Int.mul_nonneg (Int.le_of_lt (K.positive i)) (h i)) (K.covers x)
  change K.w x * f x ≤ K.integral f at hm
  by_cases hp : 0 < f x
  · have := Int.mul_pos (K.positive x) hp
    omega
  · have := h x
    omega

def Kernel.degree (K : Kernel α) (x : α) : Int := K.integral (K.M x)

def Kernel.codeg (K : Kernel α) (x y : α) : Int :=
  K.integral (fun t => K.M x t * K.M y t)

def Kernel.support (K : Kernel α) (x y : α) : Int :=
  if 0 < K.M x y then 1 else 0

def Kernel.supportSize (K : Kernel α) (x : α) : Int := K.integral (K.support x)

/-- Positive normalized equality in Stage 1 gives constant degree and
a uniform codegree bound, attained on the positive entries. For integer
numerators the scaling relation between degree and codegree is `2*c = scale*d`. -/
structure StageOne (K : Kernel α) (d c : Int) : Prop where
  dpos : 0 < d
  regular : ∀ x, K.degree x = d
  scale_relation : 2*c = K.scale * d
  bound : ∀ x y, K.codeg x y ≤ c
  on_support : ∀ x y, 0 < K.M x y → K.codeg x y = c

private theorem integrated_codeg (K : Kernel α) (h : StageOne K d c) (x : α) :
    K.integral (K.codeg x) = d*d := by
  unfold Kernel.integral Kernel.codeg
  calc
    _ = sum K.atoms (fun y => sum K.atoms (fun t => K.w y * (K.w t * (K.M x t * K.M y t)))) := by
      simp only [Kernel.integral, sum_mul_left]
    _ = sum K.atoms (fun t => sum K.atoms (fun y => K.w y * (K.w t * (K.M x t * K.M y t)))) :=
      sum_swap ..
    _ = K.integral (fun t => d * K.M x t) := by
      apply sum_congr
      intro t _
      calc
        _ = sum K.atoms (fun y => (K.w t * K.M x t) * (K.w y * K.M t y)) := by
          apply sum_congr
          intro y _
          rw [K.symm y t]
          grind only
        _ = _ := by
          rw [sum_mul_left]
          change K.w t * K.M x t * K.degree t = K.w t * (d * K.M x t)
          rw [h.regular]
          grind only
    _ = _ := by
      rw [integral_mul]
      change d * K.degree x = _
      rw [h.regular]

private theorem support_bound (K : Kernel α) (h : StageOne K d c) (x : α) :
    K.scale * K.supportSize x ≤ 2*d := by
  have hp (y : α) : c * K.support x y ≤ K.codeg x y := by
    by_cases he : 0 < K.M x y
    · simp [Kernel.support, he, h.on_support x y he]
    · simp only [Kernel.support, if_neg he, Int.mul_zero]
      exact sum_nonneg K.atoms (fun t _ => Int.mul_nonneg (Int.le_of_lt (K.positive t))
        (Int.mul_nonneg (K.nonneg x t) (K.nonneg y t)))
  have hi := integral_mono K hp
  rw [integral_mul, integrated_codeg K h] at hi
  change c * K.supportSize x ≤ d*d at hi
  have h₂ := Int.mul_le_mul_of_nonneg_left hi (by decide : (0:Int) ≤ 2)
  apply Int.le_of_mul_le_mul_left _ h.dpos
  calc
    d * (K.scale * K.supportSize x) = (K.scale*d) * K.supportSize x := by grind only
    _ = 2*(c * K.supportSize x) := by rw [← h.scale_relation]; grind only
    _ ≤ 2*(d*d) := h₂
    _ = d*(2*d) := by grind only

private theorem sq_nonneg (z : Int) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- A sum of squared deviations identifies every matrix entry. -/
theorem row_form (K : Kernel α) (h : StageOne K d c) (x y : α) :
    2 * K.M x y = K.scale * K.support x y := by
  let gap := fun z => 2 * K.M x z - K.scale * K.support x z
  have hi : K.integral (fun z => gap z * gap z) =
      4 * K.codeg x x - (4*K.scale) * K.degree x + (K.scale*K.scale) * K.supportSize x := by
    unfold Kernel.codeg Kernel.degree Kernel.supportSize
    rw [← integral_mul, ← integral_mul, ← integral_mul, ← integral_sub, ← integral_add]
    apply integral_congr
    intro z
    by_cases he : 0 < K.M x z
    · simp only [gap, Kernel.support, if_pos he, Int.mul_one]
      grind only
    · have hz : K.M x z = 0 := by have := K.nonneg x z; omega
      simp [gap, Kernel.support, hz]
  have hb := support_bound K h x
  have hs := Int.mul_le_mul_of_nonneg_left hb (Int.le_of_lt K.scale_pos)
  have hn := h.bound x x
  have hsc := h.scale_relation
  rw [h.regular] at hi
  have hz : K.integral (fun z => gap z * gap z) ≤ 0 := by grind only
  have hy := zero_of_integral_zero K (fun z => sq_nonneg (gap z)) hz y
  rcases Int.mul_eq_zero.mp hy with hy | hy <;> dsimp [gap] at hy <;> omega

/-- The total weight of each support is `2d/scale`. -/
theorem row_size (K : Kernel α) (h : StageOne K d c) (x : α) :
    K.scale * K.supportSize x = 2*d := by
  have he := integral_congr K (row_form K h x)
  rw [integral_mul, integral_mul] at he
  change 2*K.degree x = _ at he
  rw [h.regular] at he
  exact he.symm

private theorem diag_codeg (K : Kernel α) (h : StageOne K d c) (x : α) :
    K.codeg x x = c := by
  have he : 2*K.codeg x x = K.scale * K.degree x := by
    unfold Kernel.codeg Kernel.degree
    rw [← integral_mul, ← integral_mul]
    apply integral_congr
    intro y
    have hr := row_form K h x y
    by_cases hp : 0 < K.M x y
    · simp [Kernel.support, hp] at hr
      grind only
    · have : K.M x y = 0 := by have := K.nonneg x y; omega
      simp [this]
  rw [h.regular, ← h.scale_relation] at he
  omega

/-- Adjacent rows have exactly the same support. -/
theorem row_agreement (K : Kernel α) (h : StageOne K d c) {x y : α} (he : 0 < K.M x y)
    (z : α) : K.M x z = K.M y z := by
  have hi : K.integral (fun t => (K.M x t - K.M y t) * (K.M x t - K.M y t)) =
      K.codeg x x + K.codeg y y - 2 * K.codeg x y := by
    unfold Kernel.codeg
    rw [← integral_mul, ← integral_add, ← integral_sub]
    apply integral_congr
    intro t
    grind only
  rw [diag_codeg K h, diag_codeg K h, h.on_support _ _ he] at hi
  have hz : K.integral (fun t => (K.M x t - K.M y t) * (K.M x t - K.M y t)) ≤ 0 := by omega
  have ha := zero_of_integral_zero K (fun t => sq_nonneg (K.M x t - K.M y t)) hz z
  rcases Int.mul_eq_zero.mp ha with h | h <;> omega

/-- The positive cells themselves give the equivalence classes. -/
theorem support_partition (K : Kernel α) (h : StageOne K d c) :
    Equivalence (fun x y => 0 < K.M x y) := by
  constructor
  · intro x
    by_cases he : ∃ y, 0 < K.M x y
    · obtain ⟨y, hy⟩ := he
      have heq := row_agreement K h hy x
      rw [K.symm y x] at heq
      omega
    · have hf (y : α) : K.M x y = 0 := by
        have hn := K.nonneg x y
        have : ¬0 < K.M x y := fun hp => he ⟨y, hp⟩
        omega
      have hz := h.regular x
      simp [Kernel.degree, Kernel.integral, hf] at hz
      have := h.dpos
      omega
  · intro x y he
    rwa [K.symm y x]
  · intro x y z hxy hyz
    rw [row_agreement K h hxy z]
    exact hyz

/-- The quadratic form of Stage 1, with the matrix multiplied by twice its
denominator. `K.form f f ≥ 0` for nonnegative `f` is copositivity. -/
def Kernel.form (K : Kernel α) (f g : α → Int) : Int :=
  K.integral (fun x => K.integral (fun y => (K.scale - 2*K.M x y) * f x * g y))

private theorem form_symm (K : Kernel α) (f g : α → Int) :
    K.form f g = K.form g f := by
  simp only [Kernel.form, Kernel.integral, ← sum_mul_left]
  rw [sum_swap]
  apply sum_congr
  intro x _
  apply sum_congr
  intro y _
  rw [K.symm y x]
  grind only

private theorem form_add (K : Kernel α) (f g t : α → Int) :
    K.form (fun i => f i + g i) t = K.form f t + K.form g t := by
  simp only [Kernel.form, ← integral_add]
  apply integral_congr
  intro x
  apply integral_congr
  intro y
  grind only

private theorem form_mul (K : Kernel α) (c : Int) (f t : α → Int) :
    K.form (fun i => c * f i) t = c * K.form f t := by
  simp only [Kernel.form, ← integral_mul]
  apply integral_congr
  intro x
  apply integral_congr
  intro y
  grind only

private theorem form_expand (K : Kernel α) (t : Int) (f g : α → Int) :
    K.form (fun i => t*f i+g i) (fun i => t*f i+g i) =
    t*t*K.form f f + 2*t*K.form f g + K.form g g := by
  rw [form_add, form_mul, form_symm K f, form_symm K g, form_add, form_mul, form_add, form_mul,
      form_symm K g f]
  grind only

/-- The first variation at a nonnegative zero of a copositive quadratic form
is nonnegative in every nonnegative direction. Integer multiples suffice. -/
theorem first_variation (K : Kernel α)
    (copos : ∀ f : α → Int, (∀ i, 0 ≤ f i) → 0 ≤ K.form f f)
    (f g : α → Int) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hz : K.form f f = 0) : 0 ≤ K.form f g := by
  let t := K.form g g + 1
  have hp := copos g hg
  have ht : 0 < t := by dsimp [t]; omega
  have hs := copos (fun i => t*f i+g i) (fun i => Int.add_nonneg
    (Int.mul_nonneg (Int.le_of_lt ht) (hf i)) (hg i))
  rw [form_expand, hz, Int.mul_zero, Int.zero_add] at hs
  by_cases hn : K.form f g < 0
  · have hb := Int.mul_le_mul_of_nonneg_left (by omega : K.form f g ≤ -1) (Int.le_of_lt ht)
    have h₂ : 2*t*K.form f g = 2*(t*K.form f g) := by grind only
    rw [h₂] at hs
    simp only [Int.mul_neg, Int.mul_one] at hb
    dsimp only [t] at hb hs
    omega
  · omega

/-- The numerator of the centered induced-path integral. Divide by
`2 * scale³ * totalWeight³` to obtain the paper's q. -/
def Kernel.path (K : Kernel α) : Int :=
  K.integral (fun x => K.integral (fun y => K.integral (fun z =>
    K.M x y * K.M x z * (K.scale - K.M y z))))

private theorem integrated_row_form (K : Kernel α) (x : α) :
    K.form (K.M x) (K.M x) =
      2 * K.integral (fun y => K.integral (fun z => K.M x y * K.M x z * (K.scale-K.M y z))) -
        K.scale * K.degree x * K.degree x := by
  have hm : K.scale * K.degree x * K.degree x =
      K.integral (fun y => K.integral (fun z => K.scale * K.M x y * K.M x z)) := by
    apply Eq.symm
    calc
      _ = K.integral (fun y => (K.scale*K.degree x) * K.M x y) := by
        apply integral_congr
        intro y
        rw [integral_mul]
        change (K.scale * K.M x y) * K.degree x = _
        grind only
      _ = _ := integral_mul ..
  rw [hm]
  simp only [Kernel.form, ← integral_mul, ← integral_sub]
  apply integral_congr
  intro y
  apply integral_congr
  intro z
  grind only

private theorem integral_point (K : Kernel α) [DecidableEq α] (a : α) (f : α → Int) :
    K.integral (fun x => if x = a then f x else 0) = K.w a * f a := by
  calc
    _ = sum K.atoms (fun x => if a = x then K.w x * f x else 0) := by
      apply sum_congr
      intro x _
      by_cases he : x = a <;> simp [he, Ne.symm]
    _ = _ := by simp [sum_filter_eq K.atoms K.nodup, K.covers a]

private theorem form_row (K : Kernel α) (x : α) (g : α → Int) :
    K.form (K.M x) g =
      K.integral (fun y => g y * (K.scale*K.degree x - 2*K.codeg x y)) := by
  unfold Kernel.form
  have hswap (F : α → α → Int) : K.integral (fun a => K.integral (F a)) =
      K.integral (fun b => K.integral (fun a => F a b)) := by
    simp only [Kernel.integral, ← sum_mul_left]
    rw [sum_swap]
    apply sum_congr
    intro a _
    apply sum_congr
    intro b _
    grind only
  rw [hswap]
  apply integral_congr
  intro y
  unfold Kernel.codeg Kernel.degree
  rw [← integral_mul, ← integral_mul, ← integral_sub, ← integral_mul]
  apply integral_congr
  intro z
  rw [K.symm z y]
  grind only

/-- Finite weighted version of the rigidity proposition's first stage. Inputs are
regularity, copositivity (which follows from optimality of the empty
partition in the paper), and the exact path identity after clearing all
denominators. These imply the codegree bound and its equality on edges. -/
theorem stage_one_of_copositive [DecidableEq α] (K : Kernel α) {d c : Int} (hd : 0 < d)
    (reg : ∀ x, K.degree x = d) (scale : 2*c = K.scale*d)
    (copos : ∀ f : α → Int, (∀ i, 0 ≤ f i) → 0 ≤ K.form f f)
    (heq : 2*K.path = K.scale*d*d * K.integral (fun _ => 1)) :
    StageOne K d c := by
  have hint : K.integral (fun x => K.form (K.M x) (K.M x)) = 0 := by
    calc
      _ = 2*K.path - K.integral (fun _ => K.scale*d*d) := by
        unfold Kernel.path
        rw [← integral_mul, ← integral_sub]
        apply integral_congr
        intro x
        rw [integrated_row_form, reg]
      _ = 0 := by
        have hz := integral_mul K (K.scale*d*d) (fun _ => 1)
        simp only [Int.mul_one] at hz
        rw [heq, hz]
        omega
  have hz (x : α) : K.form (K.M x) (K.M x) = 0 :=
    zero_of_integral_zero K (fun y => copos (K.M y) (K.nonneg y)) (Int.le_of_eq hint) x
  have bound (x y : α) : K.codeg x y ≤ c := by
    let f := fun z => if z = y then (1 : Int) else 0
    have hp := first_variation K copos (K.M x) f (K.nonneg x)
      (fun i => by dsimp [f]; split <;> decide) (hz x)
    rw [form_row] at hp
    have he : K.integral (fun z => f z * (K.scale*K.degree x - 2*K.codeg x z)) =
        K.w y * (K.scale*d - 2*K.codeg x y) := by
      rw [← integral_point K y (fun z => K.scale*d - 2*K.codeg x z)]
      apply integral_congr
      intro z
      by_cases h : z = y <;> simp [f, h, reg]
    rw [he, ← scale] at hp
    have hn : 0 ≤ 2*c - 2*K.codeg x y := by
      apply Int.le_of_mul_le_mul_left _ (K.positive y)
      simpa only [Int.mul_zero] using hp
    omega
  refine ⟨hd, reg, scale, bound, ?_⟩
  intro x y hxy
  have he := hz x
  rw [form_row] at he
  have hn (z : α) : 0 ≤ K.M x z * (K.scale*K.degree x - 2*K.codeg x z) := by
    rw [reg, ← scale]
    exact Int.mul_nonneg (K.nonneg x z) (by have := bound x z; omega)
  have ha := zero_of_integral_zero K hn (Int.le_of_eq he) y
  rw [reg, ← scale] at ha
  rcases Int.mul_eq_zero.mp ha with h | h <;> omega

/-- Whole-number numerator of a fractional partition's editing cost.
A rational block function has values `f x / L`. The normalization of
this expression is `2 * scale * totalWeight² * L²`. -/
def Kernel.edit (K : Kernel α) (L : Int) (parts : List (α → Int)) : Int :=
  K.integral (fun x => K.integral (fun y =>
    let same := sum parts (fun f => f x * f y)
    K.M x y * (L*L - same) + (K.scale - K.M x y)*same))

/-- The empty partition is optimal among all rational fractional
partitions, with arbitrarily many nonempty block functions and arbitrary
positive common denominator. The unused weight is permissible. -/
def Kernel.EmptyOptimal (K : Kernel α) : Prop :=
  ∀ L : Int, 0 < L → ∀ parts : List (α → Int),
    (∀ f ∈ parts, ∀ i, 0 ≤ f i) → (∀ i, sum parts (fun f => f i) ≤ L) →
    K.edit L [] ≤ K.edit L parts

theorem copositive_of_empty (K : Kernel α) (h : K.EmptyOptimal)
    (f : α → Int) (hf : ∀ i, 0 ≤ f i) : 0 ≤ K.form f f := by
  let L := K.integral f + 1
  have ht := sum_nonneg K.atoms (f := fun x => K.w x * f x)
    (fun x _ => Int.mul_nonneg (Int.le_of_lt (K.positive x)) (hf x))
  have hL : 0 < L := by change 0 ≤ K.integral f at ht; dsimp [L]; omega
  have hmax (i : α) : f i ≤ L := by
    have h₁ := le_sum_of_mem K.atoms (f := fun x => K.w x * f x)
      (fun x _ => Int.mul_nonneg (Int.le_of_lt (K.positive x)) (hf x)) (K.covers i)
    have h₂ := Int.mul_le_mul_of_nonneg_right (by have := K.positive i; omega : 1 ≤ K.w i) (hf i)
    rw [Int.one_mul] at h₂
    change K.w i * f i ≤ K.integral f at h₁
    dsimp [L]
    omega
  have he := h L hL [f] (by simpa using hf) (by simpa using hmax)
  have hd : K.edit L [f] - K.edit L [] = K.form f f := by
    simp only [Kernel.edit, Kernel.form, sum_cons, sum_nil, Int.add_zero, ← integral_sub]
    apply integral_congr
    intro x
    apply integral_congr
    intro y
    grind only
  omega

/-- Discrete rigidity following the no-blocks lemma. This statement has
no codegree or first-variation premise. -/
theorem rigidity_of_empty_optimal [DecidableEq α] (K : Kernel α) {d c : Int}
    (hd : 0 < d) (reg : ∀ x, K.degree x = d) (scale : 2*c = K.scale*d)
    (opt : K.EmptyOptimal)
    (heq : 2*K.path = K.scale*d*d * K.integral (fun _ => 1)) :
    Equivalence (fun x y => 0 < K.M x y) ∧
      (∀ x y, 2 * K.M x y = K.scale * K.support x y) ∧
      (∀ x, K.scale * K.supportSize x = 2*d) := by
  have h := stage_one_of_copositive K hd reg scale (copositive_of_empty K opt) heq
  exact ⟨support_partition K h, row_form K h, row_size K h⟩

/-- Retain the last atom of each support class. -/
private noncomputable def reps (K : Kernel α) : List α → List α
  | [] => []
  | a :: tail => by
    classical
    exact if ∃ y ∈ tail, 0 < K.M y a then reps K tail else a :: reps K tail

private theorem reps_count (K : Kernel α) (eqv : Equivalence (fun x y => 0 < K.M x y))
    (xs : List α) (x : α) :
    sum (reps K xs) (fun a => K.support a x) =
      (by classical exact if ∃ y ∈ xs, 0 < K.M y x then (1 : Int) else 0) := by
  classical
  induction xs with
  | nil => simp [reps]
  | cons a xs ih =>
    have hmem : (∃ y ∈ a :: xs, 0 < K.M y x) ↔ 0 < K.M a x ∨ ∃ y ∈ xs, 0 < K.M y x := by
      simp only [List.mem_cons]
      constructor
      · rintro ⟨y, hy, hx⟩
        rcases hy with rfl | h'
        · exact Or.inl hx
        · exact Or.inr ⟨y, h', hx⟩
      · rintro (h | ⟨y, hy, hx⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨y, Or.inr hy, hx⟩
    simp only [reps, hmem]
    by_cases hc : ∃ y ∈ xs, 0 < K.M y a
    · rw [if_pos hc, ih]
      obtain ⟨y, hy, ha⟩ := hc
      by_cases hp : 0 < K.M a x
      · have he : ∃ z ∈ xs, 0 < K.M z x := ⟨y, hy, eqv.trans ha hp⟩
        simp [he]
      · simp [hp]
    · rw [if_neg hc, sum_cons, ih]
      by_cases hp : 0 < K.M a x
      · have he : ¬∃ y ∈ xs, 0 < K.M y x := by
          rintro ⟨y, hy, hx⟩
          exact hc ⟨y, hy, eqv.trans hx (eqv.symm hp)⟩
        simp [Kernel.support, hp, he]
      · simp [Kernel.support, hp]

/-- The classes cover exactly one copy of every atom. If the space is
nonempty their number `k` is positive and `2 k d = scale * totalWeight`.
Hence the normalized editing density `d/(2 scale totalWeight)` is `1/(4k)`. -/
theorem quantized [Nonempty α] (K : Kernel α) (h : StageOne K d c) :
    ∃ k : Nat, 0 < k ∧ 2*(k : Int)*d = K.scale * K.integral (fun _ => 1) := by
  let rs := reps K K.atoms
  have eqv := support_partition K h
  have hc (x : α) : sum rs (fun a => K.support a x) = 1 := by
    classical
    have he : ∃ y ∈ K.atoms, 0 < K.M y x := ⟨x, K.covers x, eqv.refl x⟩
    simpa only [if_pos he] using reps_count K eqv K.atoms x
  have hp : 0 < rs.length := by
    obtain ⟨x⟩ := ‹Nonempty α›
    have hh := hc x
    cases he : rs with
    | nil => simp [he] at hh
    | cons => simp
  refine ⟨rs.length, hp, ?_⟩
  have hm : sum rs K.supportSize = K.integral (fun _ => 1) := by
    calc
      _ = sum K.atoms (fun x => sum rs (fun r => K.w x * K.support r x)) :=
        sum_swap ..
      _ = _ := by
        apply sum_congr
        intro x _
        rw [sum_mul_left, hc]
  calc
    2*(rs.length : Int)*d = sum rs (fun _ => 2*d) := by rw [sum_const]; grind only
    _ = sum rs (fun r => K.scale*K.supportSize r) :=
      sum_congr _ (fun r _ => (row_size K h r).symm)
    _ = _ := by rw [sum_mul_left, hm]

/-- Multiplying every entry and the denominator by two preserves the
represented kernel and makes the codegree normalization integral. -/
private def twice (K : Kernel α) : Kernel α where
  atoms := K.atoms
  nodup := K.nodup
  covers := K.covers
  w := K.w
  positive := K.positive
  scale := 2*K.scale
  scale_pos := by have := K.scale_pos; omega
  M := fun x y => 2*K.M x y
  symm := by intro x y; rw [K.symm x y]
  nonneg := by intro x y; have := K.nonneg x y; omega
  bounded := by intro x y; have := K.bounded x y; omega

private theorem twice_path (K : Kernel α) : (twice K).path = 8*K.path := by
  change K.integral _ = 8*K.integral _
  rw [← integral_mul]
  apply integral_congr
  intro x
  change K.integral _ = 8*K.integral _
  rw [← integral_mul]
  apply integral_congr
  intro y
  change K.integral _ = 8*K.integral _
  rw [← integral_mul]
  apply integral_congr
  intro z
  dsimp [twice]
  grind only

private theorem twice_form (K : Kernel α) (f g : α → Int) :
    (twice K).form f g = 2*K.form f g := by
  change K.integral _ = 2*K.integral _
  rw [← integral_mul]
  apply integral_congr
  intro x
  change K.integral _ = 2*K.integral _
  rw [← integral_mul]
  apply integral_congr
  intro y
  dsimp [twice]
  grind only

/-- Finite rational weighted-matrix rigidity, with the original scaling
and no parity restriction. The equality is the cross-multiplied form
of q = τ² when the empty partition is optimal and degrees are regular.
The relation and positive class count give an explicit half-density
equal-weight block description. -/
theorem weighted_rigidity [DecidableEq α] [Nonempty α] (K : Kernel α) (d : Int)
    (hd : 0 < d) (reg : ∀ x, K.degree x = d) (opt : K.EmptyOptimal)
    (heq : 2*K.path = K.scale*d*d * K.integral (fun _ => 1)) :
    Equivalence (fun x y => 0 < K.M x y) ∧
      (∀ x y, 2 * K.M x y = K.scale * K.support x y) ∧
      (∀ x, K.scale * K.supportSize x = 2*d) ∧
      (∃ k : Nat, 0 < k ∧ 2*(k : Int)*d = K.scale * K.integral (fun _ => 1)) := by
  have hreg (x : α) : (twice K).degree x = 2*d := by
    change K.integral (fun y => 2*K.M x y) = _
    rw [integral_mul]
    change 2*K.degree x = _
    rw [reg]
  have h := stage_one_of_copositive (twice K) (d := 2*d) (c := 2*K.scale*d)
    (by omega) hreg (by change _ = (2*K.scale)*(2*d); grind only)
    (fun f hf => by rw [twice_form]; have := copositive_of_empty K opt f hf; omega)
    (by rw [twice_path]; change _ = (2*K.scale)*(2*d)*(2*d)*K.integral (fun _ => 1); grind only)
  have hs (x y : α) : (twice K).support x y = K.support x y := by
    unfold Kernel.support
    change (if 0 < 2*K.M x y then _ else _) = _
    have he : 0 < 2*K.M x y ↔ 0 < K.M x y := by omega
    simp only [he]
  have hrel : (fun x y => 0 < (twice K).M x y) = (fun x y => 0 < K.M x y) := by
    funext x y
    apply propext
    change 0 < 2*K.M x y ↔ 0 < K.M x y
    omega
  refine ⟨hrel ▸ support_partition (twice K) h, ?_, ?_, ?_⟩
  · intro x y
    have hh := row_form (twice K) h x y
    rw [hs] at hh
    change 2*(2*K.M x y) = (2*K.scale)*K.support x y at hh
    grind only
  · intro x
    have hh := row_size (twice K) h x
    have he : (twice K).supportSize x = K.supportSize x := integral_congr K (hs x)
    rw [he] at hh
    change (2*K.scale)*K.supportSize x = _ at hh
    grind only
  · obtain ⟨k, hk, hcount⟩ := quantized (twice K) h
    refine ⟨k, hk, ?_⟩
    change 2*(k : Int)*(2*d) = (2*K.scale)*K.integral (fun _ => 1) at hcount
    grind only

/-- If the empty fractional partition is optimal, positive-density
equality implies both regularity and the half-density equal-block
classification. The path equality uses only the actual integrals of the
kernel. No prior regular-degree assumption is required. -/
theorem weighted_rigidity_of_equality [DecidableEq α] [Nonempty α] (K : Kernel α)
    (opt : K.EmptyOptimal) (pos : 0 < K.integral K.degree)
    (heq : K.scale * (K.integral K.degree) * (K.integral K.degree) =
      2 * K.integral (fun _ => 1) * K.path) :
    ∃ d : Int, 0 < d ∧ (∀ x, K.degree x = d) ∧
    Equivalence (fun x y => 0 < K.M x y) ∧
    (∀ x y, 2*K.M x y = K.scale*K.support x y) ∧
    (∀ x, K.scale*K.supportSize x = 2*d) ∧
    (∃ k : Nat, 0 < k ∧ 2*(k : Int)*d = K.scale*K.integral (fun _ => 1)) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  let N := K.integral (fun _ => 1)
  let S := K.integral K.degree
  let V := K.integral (fun x => K.degree x * K.degree x)
  have hN : 0 < N := by
    have ha := le_sum_of_mem K.atoms (f := fun i => K.w i * 1)
      (fun i _ => by simp; exact Int.le_of_lt (K.positive i)) (K.covers a)
    change K.w a * 1 ≤ N at ha
    rw [Int.mul_one] at ha
    have := K.positive a
    omega
  have hc : K.scale*V ≤ 2*K.path := by
    have hn := integral_mono K (f := fun _ => 0) (g := fun x => K.form (K.M x) (K.M x))
      (fun x => copositive_of_empty K opt (K.M x) (K.nonneg x))
    have hh : K.integral (fun x => K.form (K.M x) (K.M x)) = 2*K.path-K.scale*V := by
      unfold Kernel.path V
      rw [← integral_mul, ← integral_mul, ← integral_sub]
      apply integral_congr
      intro x
      rw [integrated_row_form]
      grind only
    rw [hh] at hn
    simp only [Kernel.integral, Int.mul_zero, sum_zero] at hn
    omega
  let gap (x : α) := N*K.degree x-S
  have hvar : K.integral (fun x => gap x*gap x) = (N*N)*V - (2*N*S)*S + (S*S)*N := by
    change _ = (N*N)*(K.integral _) - (2*N*S)*(K.integral _) + (S*S)*(K.integral _)
    rw [← integral_mul K (N*N) (fun x => K.degree x * K.degree x),
      ← integral_mul K (2*N*S) K.degree, ← integral_mul K (S*S) (fun _ => 1),
      ← integral_sub, ← integral_add]
    apply integral_congr
    intro x
    dsimp [gap]
    grind only
  have hw : N*V ≤ S*S := by
    have hm := Int.mul_le_mul_of_nonneg_left hc (Int.le_of_lt hN)
    change K.scale*S*S = 2*N*K.path at heq
    apply Int.le_of_mul_le_mul_left _ K.scale_pos
    calc
      K.scale*(N*V) = N*(K.scale*V) := by grind only
      _ ≤ N*(2*K.path) := hm
      _ = K.scale*(S*S) := by grind only
  have hh : K.integral (fun x => gap x*gap x) ≤ 0 := by
    rw [hvar]
    have hm := Int.mul_le_mul_of_nonneg_left hw (Int.le_of_lt hN)
    calc
      (N*N)*V - (2*N*S)*S + (S*S)*N = N*(N*V) - N*(S*S) := by grind only
      _ ≤ 0 := by omega
  have hrow (x : α) : N*K.degree x = S := by
    have hz := zero_of_integral_zero K (fun i => sq_nonneg (gap i)) hh x
    rcases Int.mul_eq_zero.mp hz with hz | hz <;> dsimp [gap] at hz <;> omega
  let d := K.degree a
  have hS : N*d = S := hrow a
  have hreg (x : α) : K.degree x = d :=
    Int.eq_of_mul_eq_mul_left (by omega : N ≠ 0) ((hrow x).trans hS.symm)
  have hd : 0 < d := by
    by_cases hd' : 0 < d
    · exact hd'
    · have hn := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hN) (by omega : d ≤ 0)
      change 0 < S at pos
      omega
  have hpath : 2*K.path = K.scale*d*d*N := by
    apply Int.eq_of_mul_eq_mul_left (by omega : N ≠ 0)
    change K.scale*S*S = 2*N*K.path at heq
    rw [← hS] at heq
    grind only
  exact ⟨d, hd, hreg, weighted_rigidity K d hd hreg opt hpath⟩

/-- Entrywise edge probability at most one half makes the empty partition
optimal for every admissible fractional partition. -/
theorem empty_of_at_most_half (K : Kernel α) (cap : ∀ x y, 2*K.M x y ≤ K.scale) :
    K.EmptyOptimal := by
  intro L _ fs hfs _
  apply integral_mono
  intro x
  apply integral_mono
  intro y
  let C := sum fs (fun f => f x * f y)
  have hn : 0 ≤ C := sum_nonneg fs (fun f hf => Int.mul_nonneg (hfs f hf x) (hfs f hf y))
  have hm := Int.mul_nonneg (Int.sub_nonneg_of_le (cap x y)) hn
  change K.M x y*(L*L - sum [] _) + (K.scale-K.M x y)*sum [] _ ≤
    K.M x y*(L*L-C)+(K.scale-K.M x y)*C
  simp only [sum_nil, Int.sub_zero, Int.mul_zero, Int.add_zero]
  calc
    K.M x y * (L*L) ≤ K.M x y*(L*L) + (K.scale-2*K.M x y)*C := by omega
    _ = _ := by grind only

/-- Direct calculation for a half-density equivalence relation with equal
class weights, without requiring an a priori list of its classes. -/
theorem equality_of_blocks [Nonempty α] (K : Kernel α)
    (eqv : Equivalence (fun x y => 0 < K.M x y))
    (form : ∀ x y, 2*K.M x y = K.scale*K.support x y)
    (uniform : ∀ x y, K.supportSize x = K.supportSize y) :
    K.scale * K.integral K.degree * K.integral K.degree =
      2*K.integral (fun _ => 1)*K.path := by
  obtain ⟨a⟩ := ‹Nonempty α›
  let d := K.degree a
  have hr (x : α) : 2*K.degree x = K.scale*K.supportSize x := by
    exact integral_mul K 2 (K.M x) ▸ integral_mul K K.scale (K.support x) ▸
      integral_congr K (form x)
  have reg (x : α) : K.degree x = d := by
    have h₁ := hr x
    rw [uniform x a, ← hr a] at h₁
    dsimp only [d]
    omega
  have hrow (x : α) : K.form (K.M x) (K.M x) = 0 := by
    have he (y z : α) : (K.scale-2*K.M y z)*K.M x y*K.M x z = 0 := by
      by_cases hxy : 0 < K.M x y
      · by_cases hxz : 0 < K.M x z
        · have hyz : 0 < K.M y z := eqv.trans (eqv.symm hxy) hxz
          have hform := form y z
          simp [Kernel.support, hyz] at hform
          rw [hform]; simp
        · have : K.M x z = 0 := by have := K.nonneg x z; omega
          simp [this]
      · have : K.M x y = 0 := by have := K.nonneg x y; omega
        simp [this]
    simp only [Kernel.form, he, Kernel.integral, Int.mul_zero, sum_zero]
  have he (x : α) : 2 * K.integral (fun y => K.integral (fun z =>
      K.M x y * K.M x z * (K.scale-K.M y z))) = K.scale*d*d := by
    have hh := integrated_row_form K x
    rw [hrow, reg] at hh
    omega
  let N := K.integral (fun _ => 1)
  have hp : 2*K.path = (K.scale*d*d)*N := by
    unfold Kernel.path N
    rw [← integral_mul K 2, ← integral_mul K (K.scale*d*d)]
    apply integral_congr
    intro x
    simp only [Int.mul_one]
    exact he x
  have hd : K.integral K.degree = d*N := by
    unfold N
    rw [← integral_mul]
    apply integral_congr
    intro x
    simpa using reg x
  change _ = 2*N*K.path
  rw [hd]
  have hh := congrArg (fun z : Int => N*z) hp
  try dsimp only at hh
  grind only

/-- A complete iff for all finite rational kernels whose entries are at
most one half, with positive editing density. Under the entry bound, the
left side is exactly τ²=q, since `empty_of_at_most_half` attains the
true fractional-partition optimum. -/
theorem at_most_half_iff [DecidableEq α] [Nonempty α] (K : Kernel α)
    (cap : ∀ x y, 2*K.M x y ≤ K.scale) (pos : 0 < K.integral K.degree) :
    (K.scale*K.integral K.degree*K.integral K.degree =
      2*K.integral (fun _ => 1)*K.path) ↔
    Equivalence (fun x y => 0 < K.M x y) ∧
    (∀ x y, 2*K.M x y = K.scale*K.support x y) ∧
    (∀ x y, K.supportSize x = K.supportSize y) := by
  constructor
  · intro he
    obtain ⟨d, _, _, eqv, form, hsize, _⟩ := weighted_rigidity_of_equality K
      (empty_of_at_most_half K cap) pos he
    refine ⟨eqv, form, fun x y => ?_⟩
    exact Int.eq_of_mul_eq_mul_left (by have := K.scale_pos; omega : K.scale ≠ 0)
      ((hsize x).trans (hsize y).symm)
  · rintro ⟨eqv, form, uniform⟩
    exact equality_of_blocks K eqv form uniform

end Clustered.MatrixRigidity
