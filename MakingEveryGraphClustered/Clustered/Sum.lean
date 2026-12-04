import Std

/-! Elementary results on finite sums over a list. All sums use integers, so
the changes of editing cost under the four operations can have either sign. -/

namespace Clustered

def sum (xs : List α) (f : α → Int) : Int :=
  match xs with
  | [] => 0
  | x :: tail => f x + sum tail f

@[simp] theorem sum_nil (f : α → Int) : sum [] f = 0 := rfl

@[simp] theorem sum_cons (x : α) (xs : List α) (f : α → Int) :
    sum (x :: xs) f = f x + sum xs f := rfl

theorem sum_congr (xs : List α) {f g : α → Int}
    (h : ∀ x ∈ xs, f x = g x) : sum xs f = sum xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [sum_cons, sum_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

@[simp] theorem sum_zero (xs : List α) : sum xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all

theorem sum_const (xs : List α) (k : Int) : sum xs (fun _ => k) = (xs.length : Int) * k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Int.add_mul, Int.add_comm]

theorem sum_add (xs : List α) (f g : α → Int) :
    sum xs (fun x => f x + g x) = sum xs f + sum xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [sum_cons, ih]; omega

theorem sum_sub (xs : List α) (f g : α → Int) :
    sum xs (fun x => f x - g x) = sum xs f - sum xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [sum_cons, ih]; omega

theorem sum_mul_left (xs : List α) (k : Int) (f : α → Int) :
    sum xs (fun x => k * f x) = k * sum xs f := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Int.mul_add]

theorem sum_mul_right (xs : List α) (f : α → Int) (k : Int) :
    sum xs (fun x => f x * k) = sum xs f * k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Int.add_mul]

theorem sum_swap (xs : List α) (ys : List β) (f : α → β → Int) :
    sum xs (fun x => sum ys (f x)) = sum ys (fun y => sum xs (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [sum_cons, sum_add, ih]

theorem sum_nonneg (xs : List α) {f : α → Int} (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ sum xs f := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [sum_cons]
    omega

theorem le_sum_of_mem (xs : List α) {f : α → Int}
    (h : ∀ x ∈ xs, 0 ≤ f x) {a : α} (ha : a ∈ xs) : f a ≤ sum xs f := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rw [sum_cons]
    have hxs : ∀ x ∈ xs, 0 ≤ f x := fun x hx => h x (by simp [hx])
    rcases List.mem_cons.mp ha with hEq | hm
    · subst a
      have := sum_nonneg xs hxs
      omega
    · have := ih hxs hm
      have := h b (by simp)
      omega

theorem sum_filter_eq [DecidableEq α] (xs : List α) (hxs : xs.Nodup) (a : α)
    (f : α → Int) :
    sum xs (fun x => if a = x then f x else 0) = if a ∈ xs then f a else 0 := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    have hb := (List.nodup_cons.mp hxs).1
    have ht := (List.nodup_cons.mp hxs).2
    by_cases hab : a = b
    · subst a
      simp [ih ht, hb]
    · simp [hab, ih ht]

/-- Form without division of the variance identity; the right side counts
ordered pairs, including the zero terms on the diagonal. -/
theorem sum_sq_difference (xs : List α) (f : α → Int) :
    sum xs (fun a => sum xs (fun b => (f a - f b) * (f a - f b))) =
      2 * ((xs.length : Int) * sum xs (fun x => f x * f x) - sum xs f * sum xs f) := by
  calc
    _ = sum xs (fun a => sum xs (fun b => f a * f a - 2 * f a * f b + f b * f b)) := by
      apply sum_congr
      intro a _
      apply sum_congr
      intro b _
      grind
    _ = _ := by
      simp only [sum_add, sum_sub, sum_const, sum_mul_left, sum_mul_right]
      grind

theorem sum_cauchy (xs : List α) (f : α → Int) :
    sum xs f * sum xs f ≤ (xs.length : Int) * sum xs (fun x => f x * f x) := by
  have h := sum_nonneg xs (f := fun a => sum xs (fun b => (f a - f b) * (f a - f b)))
    (fun a _ => sum_nonneg xs (fun b _ => by
      by_cases h : 0 ≤ f a - f b
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)))
  rw [sum_sq_difference] at h
  omega

end Clustered
