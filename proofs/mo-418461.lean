import OMAStatements.S_mo_418461
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418461.main) := by
  intro h
  let x : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  let y : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 0; -1, 0, 0, 0; 0, 1, 0, 1; -3, 0, 0, 0]
  have hx3 : x ^ 3 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
  have hM : x * y - y * x + 1 = Matrix.vecMulVec ![0, 1, 0, 1] ![0, 3, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x, y, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMulVec_apply, Matrix.one_apply] <;>
      norm_num
  have hr : (x * y - y * x + 1).rank = 1 := by
    apply le_antisymm
    · rw [hM]; exact Matrix.rank_vecMulVec_le _ _
    · let r : Matrix (Fin 1) (Fin 4) ℂ := !![0, 1/3, 0, 0]
      let c : Matrix (Fin 4) (Fin 1) ℂ := !![0; 1; 0; 0]
      have h1 : r * (x * y - y * x + 1) * c = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        rw [hM]
        ext i j
        fin_cases i; fin_cases j
        simp [r, c, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMulVec_apply,
          Matrix.vecHead, Matrix.vecTail]
      have h2 : (r * (x * y - y * x + 1) * c).rank = 1 := by
        rw [h1, Matrix.rank_one]
        simp
      calc 1 = (r * (x * y - y * x + 1) * c).rank := h2.symm
        _ ≤ (r * (x * y - y * x + 1)).rank := Matrix.rank_mul_le_left _ _
        _ ≤ _ := Matrix.rank_mul_le_right _ _
  exact h 4 x y ⟨3, hx3⟩ hr hx3
