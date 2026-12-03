import OMAStatements.S_mo_262346
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262346.main := by
  intro p q block
  intro R
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Matrix.PosSemidef.one.submatrix block
  · have h : R = ((1 : Matrix (Fin q) (Fin q) ℝ).submatrix block id) *
        ((1 : Matrix (Fin q) (Fin q) ℝ).submatrix id block) := by
      ext i j; simp [R, Matrix.mul_apply, Matrix.one_apply]
    rw [h]
    refine (Matrix.rank_mul_le_right _ _).trans ?_
    simpa using Matrix.rank_le_card_height ((1 : Matrix (Fin q) (Fin q) ℝ).submatrix id block)
  · intro i; simp [R]
  · intro i j h; simp [R, Matrix.one_apply, h]
