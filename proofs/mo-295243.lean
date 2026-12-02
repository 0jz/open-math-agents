import OMAStatements.S_mo_295243
import Mathlib

open OMA.S_mo_295243

theorem OMA.solution : type_of% @OMA.S_mo_295243.main := by
  intro n k A hn _ hrow
  have hmul : A.mulVec (fun _ : Fin n => (1 : ℤ)) = fun _ : Fin n => (k : ℤ) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, mul_one]
    exact hrow i
  have hadj : (A.adjugate * A).mulVec (fun _ : Fin n => (1 : ℤ)) =
      fun _ : Fin n => A.det := by
    rw [Matrix.adjugate_mul]
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
  have heq : A.adjugate.mulVec (fun _ : Fin n => (k : ℤ)) = fun _ : Fin n => A.det := by
    rw [← hmul, Matrix.mulVec_mulVec, hadj]
  have hdvd : (k : ℤ) ∣ A.det := by
    have h0 := congrFun heq ⟨0, hn⟩
    refine ⟨∑ j : Fin n, A.adjugate ⟨0, hn⟩ j, ?_⟩
    rw [← h0]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨hdvd, fun hne => ?_⟩
  have hdvd_abs : (k : ℤ) ∣ |A.det| := by
    rcases le_or_gt 0 A.det with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]
      exact hdvd.neg_right
  exact Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
