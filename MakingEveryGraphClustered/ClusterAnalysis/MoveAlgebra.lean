import ClusterAnalysis.Moves

open MeasureTheory Set
noncomputable section
namespace ClusterAnalysis

inductive GraphonOp where
  | newBlock | join | split | single
  deriving DecidableEq

def inside (u x : Option ℕ) : Bool := u.isSome && (u == x)
def oldLabel (u : Option ℕ) := u.map (fun i => 2*i+2)
def splitLabel (u : Option ℕ) := u.map (fun i => 2*i+1)

@[simp] theorem same_old_old (x y : Option ℕ) : sameLabel (oldLabel x) (oldLabel y) = sameLabel x y := by
  cases x <;> cases y <;> simp [sameLabel, oldLabel,labelWeight]
@[simp] theorem same_split_split (x y : Option ℕ) : sameLabel (splitLabel x) (splitLabel y) = sameLabel x y := by
  cases x <;> cases y <;> simp [sameLabel, splitLabel,labelWeight]
@[simp] theorem same_old_split (x y : Option ℕ) : sameLabel (oldLabel x) (splitLabel y) = 0 := by
  cases x <;> cases y <;> simp [sameLabel,oldLabel,splitLabel,labelWeight]; omega
@[simp] theorem same_split_old (x y : Option ℕ) : sameLabel (splitLabel x) (oldLabel y) = 0 := by
  cases x <;> cases y <;> simp [sameLabel,oldLabel,splitLabel,labelWeight]; omega
@[simp] theorem same_old_fresh (x : Option ℕ) : sameLabel (oldLabel x) (some 0) = 0 := by
  cases x <;> simp [sameLabel,oldLabel,labelWeight]
@[simp] theorem same_fresh_old (x : Option ℕ) : sameLabel (some 0) (oldLabel x) = 0 := by
  cases x <;> simp [sameLabel,oldLabel,labelWeight]
@[simp] theorem same_none_first (x : Option ℕ) : sameLabel none x = 0 := rfl
@[simp] theorem same_none_last (x : Option ℕ) : sameLabel x none = 0 := by cases x <;> simp [sameLabel,labelWeight]
@[simp] theorem same_fresh_fresh : sameLabel (some 0) (some 0) = 1 := by norm_num [sameLabel,labelWeight]
@[simp] theorem same_some_some (i j : ℕ) : sameLabel (some i) (some j) = if j=i then 1 else 0 := by simp [sameLabel,labelWeight]
/-- Label received when the edge to the pivot is absent. -/
def noLabel (op : GraphonOp) (u x : Option ℕ) : Option ℕ :=
  match op with
  | .newBlock | .split => oldLabel x
  | .join => if inside u x then some 0 else oldLabel x
  | .single => if inside u x then none else oldLabel x

/-- Label received when the edge to the pivot is present. -/
def yesLabel (op : GraphonOp) (u x : Option ℕ) : Option ℕ :=
  match op with
  | .newBlock => if inside u x then oldLabel x else some 0
  | .join => some 0
  | .split => if inside u x then oldLabel x else splitLabel x
  | .single => oldLabel x

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
def hardPart (μ : Measure α) (b : α → Option ℕ) (hb : Measurable b) : FractionalPartition α μ :=
  mixPart μ b b hb hb (fun _ => 0) measurable_const (by simp)

@[simp] theorem hardPart_collision (b : α → Option ℕ) (hb : Measurable b) (x y : α) :
    collision (hardPart μ b hb) x y = sameLabel (b x) (b y) := by
  simp [hardPart,collision_mix,mixCollision]

def movePart (μ : Measure α) (b : α → Option ℕ) (hb : Measurable b) (v : α) (op : GraphonOp)
    (W : α × α → ℝ) (hm : Measurable W) (hw : ∀ y, W (v,y) ∈ Icc (0:ℝ) 1) :
    FractionalPartition α μ :=
  mixPart μ (fun x => noLabel op (b v) (b x)) (fun x => yesLabel op (b v) (b x))
    ((Measurable.of_discrete (f := noLabel op (b v))).comp hb) ((Measurable.of_discrete (f := yesLabel op (b v))).comp hb)
    (fun x => W (v,x)) (hm.comp measurable_prodMk_left) (Filter.Eventually.of_forall hw)

def moveCollision (op : GraphonOp) (v x y : Option ℕ) (p q : ℝ) : ℝ :=
  mixCollision (noLabel op v x) (yesLabel op v x) (noLabel op v y) (yesLabel op v y) p q

theorem movePart_collision (b : α → Option ℕ) (hb : Measurable b) (v : α) (op : GraphonOp)
    (W : α × α → ℝ) (hm hw) (x y : α) :
    collision (movePart μ b hb v op W hm hw) x y = moveCollision op (b v) (b x) (b y) (W (v,x)) (W (v,y)) :=
  collision_mix ..

def errorAt (x y : Option ℕ) (p : ℝ) : ℝ := p + (1-2*p)*sameLabel x y

def signedChange (op : GraphonOp) (v x y : Option ℕ) (p q r : ℝ) : ℝ :=
  (1-2*r)*(moveCollision op v x y p q - sameLabel x y)

def weightedChange (v x y : Option ℕ) (p q r : ℝ) : ℝ :=
  signedChange .newBlock v x y p q r + signedChange .join v x y p q r +
  signedChange .split v x y p q r + 2*signedChange .single v x y p q r

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 15000000 in
/-- Three independent sampled vertices, with private singleton labels
represented by none. The four actual fractional relabellings above give the
entire identity, including configurations in the dust. -/
theorem graphon_local_accounting (v x y : Option ℕ) (p q r : ℝ) :
    weightedChange v x y p q r + weightedChange x y v r p q + weightedChange y v x q r p =
    4*(p*q*(1-r)+p*r*(1-q)+q*r*(1-p)) -
    2*(errorAt v x p*errorAt v y q + errorAt x y r*errorAt x v p + errorAt y v q*errorAt y x r) := by
  cases v with
  | none =>
    cases x with
    | none => cases y <;> simp [weightedChange,signedChange,moveCollision,mixCollision,errorAt,noLabel,yesLabel,inside] <;> ring
    | some j =>
      cases y with
      | none => simp [weightedChange,signedChange,moveCollision,mixCollision,errorAt,noLabel,yesLabel,inside]; ring
      | some k =>
        by_cases hjk : j = k
        · subst k; simp [weightedChange,signedChange,moveCollision,mixCollision,errorAt,noLabel,yesLabel,inside]; ring
        · simp [weightedChange,signedChange,moveCollision,mixCollision,errorAt,noLabel,yesLabel,inside,hjk,Ne.symm hjk]; ring
  | some i =>
    cases x with
    | none =>
      cases y with
      | none => simp [weightedChange,signedChange,moveCollision,mixCollision,errorAt,noLabel,yesLabel,inside]; ring
      | some k =>
        by_cases hik : i = k
        · subst k; simp [weightedChange,signedChange,moveCollision,mixCollision,errorAt,noLabel,yesLabel,inside]; ring
        · simp [weightedChange,signedChange,moveCollision,mixCollision,errorAt,noLabel,yesLabel,inside,hik,Ne.symm hik]; ring
    | some j =>
      cases y with
      | none =>
        by_cases hij : i = j
        · subst j; simp [weightedChange,signedChange,moveCollision,mixCollision,errorAt,noLabel,yesLabel,inside]; ring
        · simp [weightedChange,signedChange,moveCollision,mixCollision,errorAt,noLabel,yesLabel,inside,hij,Ne.symm hij]; ring
      | some k =>
        by_cases hij : i = j
        · subst j
          by_cases hik : i = k
          · subst k; simp [weightedChange,signedChange,moveCollision,mixCollision,errorAt,noLabel,yesLabel,inside]; ring
          · simp [weightedChange,signedChange,moveCollision,mixCollision,errorAt,noLabel,yesLabel,inside,hik,Ne.symm hik]; ring
        · by_cases hik : i = k
          · subst k; simp [weightedChange,signedChange,moveCollision,mixCollision,errorAt,noLabel,yesLabel,inside,hij,Ne.symm hij]; ring
          · by_cases hjk : j = k
            · subst k; simp [weightedChange,signedChange,moveCollision,mixCollision,errorAt,noLabel,yesLabel,inside,hij,Ne.symm hij]; ring
            · simp [weightedChange,signedChange,moveCollision,mixCollision,errorAt,noLabel,yesLabel,inside,hij,Ne.symm hij,hik,Ne.symm hik,hjk,Ne.symm hjk]; ring

end ClusterAnalysis
