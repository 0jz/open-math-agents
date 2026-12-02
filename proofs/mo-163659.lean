import OMAStatements.S_mo_163659
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_163659.main := by
  intro n A hA x C
  have hE : 0 ≤ OMA.S_mo_163659.entrySquares A := by
    unfold OMA.S_mo_163659.entrySquares
    positivity
  have hM : 0 ≤ OMA.S_mo_163659.minorSquares A := by
    unfold OMA.S_mo_163659.minorSquares
    positivity
  have hinv : A⁻¹ = A.adjugate := by
    rw [Matrix.inv_def, hA]; simp
  have key : OMA.S_mo_163659.entrySquares A⁻¹ = OMA.S_mo_163659.minorSquares A := by
    unfold OMA.S_mo_163659.entrySquares OMA.S_mo_163659.minorSquares
    rw [hinv]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, mul_pow, ← pow_mul,
      mul_comm (j + i : ℕ) 2, pow_mul]
    simp
  have f1 : OMA.S_mo_163659.frobeniusNorm A = Real.sqrt (OMA.S_mo_163659.entrySquares A) := rfl
  have f2 : OMA.S_mo_163659.frobeniusNorm A⁻¹ = Real.sqrt (OMA.S_mo_163659.minorSquares A) := by
    rw [← key]; rfl
  rw [f1, f2]
  refine ⟨⟨fun ⟨h1, h2⟩ => ?_, fun ⟨hx, h⟩ => ?_⟩, ?_⟩
  · have hx : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg _) h1
    rw [Real.sqrt_lt' hx] at h1 h2
    exact ⟨hx, max_lt h1 h2⟩
  · rw [Real.sqrt_lt' hx, Real.sqrt_lt' hx]
    exact ⟨lt_of_le_of_lt (le_max_left _ _) h, lt_of_le_of_lt (le_max_right _ _) h⟩
  · rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hE]

