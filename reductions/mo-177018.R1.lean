import OMAStatements.S_mo_177018

/-!
Dense visiting gives both extremal geometry conclusions by targeting opposite
corners and configurations concentrated at the origin. The remaining
hypotheses concern the torus orbit and the two-molecule examples.
-/

namespace OMA.R_mo_177018_R1

open MeasureTheory OMA.S_mo_177018
open scoped BigOperators

theorem reflect_mem (r : ℝ) : reflect r ∈ Set.Icc 0 1 := by
  unfold reflect
  have lower := Int.fract_nonneg (r / 2)
  have upper := Int.fract_lt_one (r / 2)
  have absBound : |2 * Int.fract (r / 2) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨sub_nonneg.mpr absBound, sub_le_self _ (abs_nonneg _)⟩

theorem separation_upper {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ j, a j ∈ Set.Icc 0 1) (hb : ∀ j, b j ∈ Set.Icc 0 1) :
    separation a b ≤ Real.sqrt d := by
  unfold separation
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
      have h : |a j - b j| ≤ 1 := abs_le.mpr ⟨by linarith [(ha j).1, (hb j).2],
        by linarith [(ha j).2, (hb j).1]⟩
      nlinarith [sq_abs (a j - b j), abs_nonneg (a j - b j)]
    _ = _ := by simp

theorem separation_lower {d : ℕ} {a b : Fin d → ℝ} {q : ℝ}
    (nonnegative : 0 ≤ q) (distances : ∀ j, q ≤ b j - a j) :
    q * Real.sqrt d ≤ separation a b := by
  have bound : (d : ℝ) * q ^ 2 ≤ ∑ j, (a j - b j) ^ 2 := by
    calc
      _ = ∑ _ : Fin d, q ^ 2 := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        have h := pow_le_pow_left₀ nonnegative (distances j) 2
        nlinarith
  unfold separation
  have h := Real.sqrt_le_sqrt bound
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq nonnegative, mul_comm] at h
  exact h

theorem farthest_from_others {n d : ℕ} (many : 2 ≤ n) (positiveDim : 0 < d)
    {x v : Configuration n d} (dense : VisitsEveryConfiguration x v) (i : Fin n) :
    IsLUB {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
      ∀ j : Fin n, j ≠ i → r ≤ separation (position x v t i) (position x v t j)}
      (Real.sqrt d) := by
  classical
  have rootPositive : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast positiveDim)
  constructor
  · rintro r ⟨t, _, all⟩
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr many
    obtain ⟨j, ne⟩ := exists_ne i
    exact (all j ne).trans (separation_upper (fun k => reflect_mem _) fun k => reflect_mem _)
  · intro r upper
    by_contra! small
    let q := (max r 0 / Real.sqrt (d : ℝ) + 1) / 2
    have baseLess : max r 0 / Real.sqrt (d : ℝ) < 1 := by
      apply (div_lt_iff₀ rootPositive).mpr
      simpa using max_lt small rootPositive
    have qNonnegative : 0 ≤ q := by
      dsimp [q]
      have := div_nonneg (le_max_right r 0) rootPositive.le
      linarith
    have qSmall : q < 1 := by dsimp [q]; linarith
    have rLess : r < q * Real.sqrt (d : ℝ) := by
      apply (div_lt_iff₀ rootPositive).mp
      refine (div_le_div_of_nonneg_right (le_max_left r 0) rootPositive.le).trans_lt ?_
      dsimp [q]
      linarith
    let δ := (1 - q) / 2
    have δPositive : 0 < δ := by dsimp [δ]; linarith
    let corner : Configuration n d := fun j _ => if j = i then 0 else 1
    have cornerMem : corner ∈ unitCube n d := by
      intro j k
      by_cases hj : j = i <;> simp [corner, hj]
    obtain ⟨t, time, near⟩ := dense corner cornerMem δ δPositive
    have membership : q * Real.sqrt (d : ℝ) ∈
        {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
          ∀ j : Fin n, j ≠ i → r ≤ separation (position x v t i) (position x v t j)} := by
      refine ⟨t, time, fun j ne => separation_lower qNonnegative ?_⟩
      intro k
      have nearI : |position x v t i k - 0| < δ := by simpa [corner] using near i k
      have nearJ : |position x v t j k - 1| < δ := by simpa [corner, ne] using near j k
      have iUpper := (abs_lt.mp nearI).2
      have jLower := (abs_lt.mp nearJ).1
      dsimp [δ] at *
      linarith
    exact (not_le_of_gt rLess) (upper membership)

theorem minimum_spread {n d : ℕ} (positiveDim : 0 < d)
    {x v : Configuration n d} (dense : VisitsEveryConfiguration x v) :
    IsGLB {vol : ℝ | ∃ t side : ℝ, 0 ≤ t ∧ 0 ≤ side ∧
      FitsInSubcube (position x v t) side ∧ vol = side ^ d} 0 := by
  constructor
  · rintro vol ⟨t, side, time, hside, fit, rfl⟩
    exact pow_nonneg hside d
  · intro a lower
    by_contra! aPositive
    let δ : ℝ := min 1 (a / 2)
    have δPositive : 0 < δ := lt_min zero_lt_one (by positivity)
    have δLeOne : δ ≤ 1 := min_le_left _ _
    have δSmall : δ < a := (min_le_right _ _).trans_lt (by linarith)
    let target : Configuration n d := fun _ _ => 0
    have htarget : target ∈ unitCube n d := by intro i j; simp [target]
    obtain ⟨t, time, near⟩ := dense target htarget δ δPositive
    have fit : FitsInSubcube (position x v t) δ := by
      refine ⟨fun _ => 0, fun j => ⟨le_rfl, by simpa using δLeOne, ?_⟩⟩
      intro i
      have nonnegative : 0 ≤ position x v t i j := (reflect_mem _).1
      have upper := (abs_lt.mp (near i j)).2
      exact ⟨nonnegative, by simpa [target] using upper.le⟩
    have aLe : a ≤ δ ^ d := lower ⟨t, δ, time, δPositive.le, fit, rfl⟩
    have powerLe : δ ^ d ≤ δ := by
      simpa using pow_le_pow_of_le_one δPositive.le δLeOne (Nat.one_le_iff_ne_zero.mpr positiveDim.ne')
    exact (not_le_of_gt δSmall) (aLe.trans powerLe)

def H1 : Prop := ∀ (n d : ℕ) (x v : Configuration n d), x ∈ unitCube n d →
  (VisitsEveryConfiguration x v ↔ NoIntegerRelation v)

def H2 : Prop := ∀ (x v : Configuration 2 2), x ∈ unitCube 2 2 →
  MeetsSpeedAndAngleConditions v → ∃ t : ℝ, 0 ≤ t ∧
    2 / 3 ≤ separation (position x v t 0) (position x v t 1)

def H3 : Prop := MeetsSpeedAndAngleConditions exampleVelocity

def H4 : Prop :=
  (∀ ε : ℝ, 0 < ε → 0 < volume {x : Configuration 2 2 |
    x ∈ unitCube 2 2 ∧ CollisionFree x exampleVelocity ∧ ∀ t : ℝ, 0 ≤ t →
      separation (position x exampleVelocity t 0) (position x exampleVelocity t 1) < 2 / 3 + ε}) ∧
  0 < volume {x : Configuration 2 2 |
    x ∈ unitCube 2 2 ∧ CollisionFree x exampleVelocity ∧ ∀ t : ℝ, 0 ≤ t →
      ¬ FitsInSubcube (position x exampleVelocity t) (1 / 20)}

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_177018.main := by
  intro dense separationTwo angleExample obstruction
  refine ⟨dense, ?_, separationTwo, angleExample, obstruction⟩
  intro n d hn hd x v hx independent
  have visits := (dense n d x v hx).mpr independent
  exact ⟨farthest_from_others hn hd visits, minimum_spread hd visits⟩

end OMA.R_mo_177018_R1
