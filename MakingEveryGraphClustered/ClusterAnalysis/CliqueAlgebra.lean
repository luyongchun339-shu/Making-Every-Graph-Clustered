import ClusterAnalysis.MoveIntegration

open Set
noncomputable section
namespace ClusterAnalysis

theorem same_binary (a b : Option ℕ) : sameLabel a b = 0 ∨ sameLabel a b = 1 := by
  cases a <;> cases b <;> simp [sameLabel,labelWeight]
  tauto

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 6000000 in
/-- The split operation separates opposite Bernoulli outcomes within an old
block. Joining the pivot block changes precisely its external cross pairs. -/
theorem split_join_changes (v x y : Option ℕ) (p q r : ℝ) :
    signedChange .split v x y p q r =
      (2*r-1)*sameLabel x y*(1-sameLabel v x)*(p*(1-q)+q*(1-p)) ∧
    signedChange .join v x y p q r - signedChange .newBlock v x y p q r =
      (1-2*r)*(sameLabel v x*(1-sameLabel v y)*q + sameLabel v y*(1-sameLabel v x)*p) := by
  cases v with
  | none =>
    cases x with
    | none => cases y <;> simp [signedChange,moveCollision,mixCollision,noLabel,yesLabel,inside]
    | some j =>
      cases y with
      | none => simp [signedChange,moveCollision,mixCollision,noLabel,yesLabel,inside]
      | some k =>
        by_cases hjk : j = k
        · subst k; simp [signedChange,moveCollision,mixCollision,noLabel,yesLabel,inside]; ring
        · simp [signedChange,moveCollision,mixCollision,noLabel,yesLabel,inside,hjk,Ne.symm hjk]
  | some i =>
    cases x with
    | none =>
      cases y with
      | none => simp [signedChange,moveCollision,mixCollision,noLabel,yesLabel,inside]
      | some k =>
        by_cases hik : i = k
        · subst k; simp [signedChange,moveCollision,mixCollision,noLabel,yesLabel,inside]; constructor; ring
        · simp [signedChange,moveCollision,mixCollision,noLabel,yesLabel,inside,hik,Ne.symm hik]
    | some j =>
      cases y with
      | none =>
        by_cases hij : i = j
        · subst j; simp [signedChange,moveCollision,mixCollision,noLabel,yesLabel,inside]; constructor; ring
        · simp [signedChange,moveCollision,mixCollision,noLabel,yesLabel,inside,hij,Ne.symm hij]
      | some k =>
        by_cases hij : i = j
        · subst j
          by_cases hik : i = k
          · subst k; constructor <;> simp [signedChange,moveCollision,mixCollision,noLabel,yesLabel,inside]; ring_nf; simp
          · simp [signedChange,moveCollision,mixCollision,noLabel,yesLabel,inside,hik,Ne.symm hik]; constructor; ring
        · by_cases hik : i = k
          · subst k; simp [signedChange,moveCollision,mixCollision,noLabel,yesLabel,inside,hij,Ne.symm hij]; constructor; ring
          · by_cases hjk : j = k
            · subst k; simp [signedChange,moveCollision,mixCollision,noLabel,yesLabel,inside,hij,Ne.symm hij]; ring
            · simp [signedChange,moveCollision,mixCollision,noLabel,yesLabel,inside,hij,Ne.symm hij,hik,Ne.symm hik,hjk,Ne.symm hjk]


theorem split_nonneg_of_clique (v x y : Option ℕ) (p q r : ℝ) (hp : p ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1) (hc : sameLabel x y = 1 → r = 1) :
    0 ≤ signedChange .split v x y p q r := by
  rw [(split_join_changes ..).1]
  rcases same_binary x y with h|h
  · simp [h]
  · rw [h,hc h]
    rcases same_binary v x with h'|h' <;> simp [h']
    exact add_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hq.2)) (mul_nonneg hq.1 (sub_nonneg.mpr hp.2))

private theorem adjacent_of_split (v x y : Option ℕ) (p q r : ℝ)
    (hb : sameLabel v x = 1) (hc : sameLabel v y = 0) (hp : p = 1)
    (hq : q ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (hz : signedChange .split y v x q r p = 0) : q*(1-r) = 0 := by
  rw [(split_join_changes ..).1, hp,hb,same_symm y v,hc] at hz
  norm_num at hz
  linarith [mul_nonneg hq.1 (sub_nonneg.mpr hr.2),mul_nonneg hr.1 (sub_nonneg.mpr hq.2)]

/-- Under neutrality of splitting, merging the pivot block with its new
neighborhood block saves the whole cross-error contribution. -/
theorem merge_gain (v x y : Option ℕ) (p q r : ℝ)
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (hpx : sameLabel v x = 1 → p = 1) (hpy : sameLabel v y = 1 → q = 1)
    (hsx : signedChange .split x y v r p q = 0) (hsy : signedChange .split y v x q r p = 0) :
    signedChange .join v x y p q r - signedChange .newBlock v x y p q r =
      -(sameLabel v x * errorAt v y q + sameLabel v y * errorAt v x p) := by
  rw [(split_join_changes ..).2]
  rcases same_binary v x with hx|hx <;> rcases same_binary v y with hy|hy
  · simp [hx,hy]
  · have hh : p*(1-r)=0 := by
      rw [(split_join_changes ..).1,hpy hy,same_symm y v,hy] at hsx
      have hxy : sameLabel x y = 0 := by
        cases v <;> cases x <;> cases y <;> simp_all [sameLabel,labelWeight]
        exact Ne.symm hx
      rw [hxy] at hsx
      norm_num at hsx
      linarith [mul_nonneg hp.1 (sub_nonneg.mpr hr.2),mul_nonneg hr.1 (sub_nonneg.mpr hp.2)]
    simp [hx,hy,errorAt]
    linarith
  · have hh := adjacent_of_split v x y p q r hx hy (hpx hx) hq hr hsy
    simp [hx,hy,errorAt]
    linarith
  · simp [hx,hy,errorAt,hpx hx,hpy hy]
    ring

end ClusterAnalysis
