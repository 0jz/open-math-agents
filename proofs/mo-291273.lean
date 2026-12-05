import OMAStatements.S_mo_291273
import Mathlib

open OMA.S_mo_291273

lemma oma291273_ray_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (k : ℕ) : 0 ≤ sSup (rayleighValues P π k) := by
  apply Real.sSup_nonneg
  rintro a (rfl | ⟨f, -, -, rfl⟩)
  · exact le_refl _
  · unfold OMA.S_mo_291273.energy
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hπ i).le (sq_nonneg _))

lemma oma291273_gap_le {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (k : ℕ) : gapRatio P π k ≤ 1 / ((k : ℝ) + 1) := by
  unfold OMA.S_mo_291273.gapRatio
  have h := oma291273_ray_nonneg P π hπ (k + 1)
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  exact div_le_div_of_nonneg_right (by linarith) hk

lemma oma291273_gap_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (k : ℕ) : gapRatio P π k ≤ 1 := by
  refine (oma291273_gap_le P π hπ k).trans ?_
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [div_le_one (by linarith)]
  linarith

lemma oma291273_contraction {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (π : ι → ℝ) (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 < π i)
    (hstat : ∀ j, ∑ i, π i * P i j = π j) (f : ι → ℝ) :
    energy π (Matrix.mulVec P f) ≤ energy π f := by
  unfold OMA.S_mo_291273.energy
  have key : ∀ i, (Matrix.mulVec P f) i ^ 2 ≤ ∑ j, P i j * f j ^ 2 := by
    intro i
    have hm : (Matrix.mulVec P f) i = ∑ j, P i j * f j := rfl
    rw [hm]
    have h1 : ∀ m : ℝ, ∑ j, P i j * (f j - m) ^ 2
        = ∑ j, P i j * f j ^ 2 - 2 * m * (∑ j, P i j * f j) + m ^ 2 * ∑ j, P i j := by
      intro m
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h2 : 0 ≤ ∑ j, P i j * (f j - ∑ j, P i j * f j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hP i j) (sq_nonneg _))
    rw [h1, hrow i] at h2
    nlinarith
  calc ∑ i, π i * (Matrix.mulVec P f) i ^ 2
      ≤ ∑ i, π i * ∑ j, P i j * f j ^ 2 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (key i) (hπ i).le)
    _ = ∑ i, ∑ j, π i * P i j * f j ^ 2 := by simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ j, ∑ i, π i * P i j * f j ^ 2 := Finset.sum_comm
    _ = ∑ j, π j * f j ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_mul, hstat j]

lemma oma291273_ray_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (π : ι → ℝ) (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 < π i)
    (hstat : ∀ j, ∑ i, π i * P i j = π j) :
    sSup (rayleighValues P π (0 + 1)) ≤ 1 := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro a (rfl | ⟨f, -, hf, rfl⟩)
  · exact zero_le_one
  · have h := oma291273_contraction P π hP hrow hπ hstat f
    rw [hf] at h
    simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_291273.main := by
  intro ι _ _ P π hP hrow hπ hsum hstat K
  unfold OMA.S_mo_291273.pseudoGap OMA.S_mo_291273.truncatedGap
  have hb : BddAbove (Set.range (gapRatio P π)) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact oma291273_gap_le_one P π hπ k⟩
  have hg0 : 0 ≤ gapRatio P π 0 := by
    unfold OMA.S_mo_291273.gapRatio
    have h := oma291273_ray_one_le P π hP hrow hπ hstat
    exact div_nonneg (by linarith) (by positivity)
  have h0 : 0 ≤ sSup (Set.range (gapRatio P π)) := le_trans hg0 (le_csSup hb ⟨0, rfl⟩)
  have hbT : BddAbove {a | a = 0 ∨ ∃ k < K, a = gapRatio P π k} :=
    ⟨1, by
      rintro a (rfl | ⟨k, -, rfl⟩)
      · exact zero_le_one
      · exact oma291273_gap_le_one P π hπ k⟩
  have hT0 : 0 ≤ sSup {a | a = 0 ∨ ∃ k < K, a = gapRatio P π k} :=
    le_csSup hbT (Or.inl rfl)
  constructor
  · refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro a (rfl | ⟨k, -, rfl⟩)
    · exact h0
    · exact le_csSup hb ⟨k, rfl⟩
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < K
    · have h1 : gapRatio P π k ≤ sSup {a | a = 0 ∨ ∃ k < K, a = gapRatio P π k} :=
        le_csSup hbT (Or.inr ⟨k, hk, rfl⟩)
      have h2 : (0 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by positivity
      linarith
    · have h1 := oma291273_gap_le P π hπ k
      have hK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast not_lt.1 hk
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
