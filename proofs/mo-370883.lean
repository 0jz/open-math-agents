import OMAStatements.S_mo_370883
import Mathlib

open Polynomial

private def linMat (v : Fin 2 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![v 0, v 1, 0], ![v 1, 0, v 1], ![0, v 1, -v 0]]

private def linMap : (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun := linMat
  map_add' u v := by
    ext i j
    change linMat (u + v) i j = linMat u i j + linMat v i j
    fin_cases i <;> fin_cases j <;> simp [linMat]
    ring
  map_smul' c v := by
    ext i j
    change linMat (c • v) i j = c * linMat v i j
    fin_cases i <;> fin_cases j <;> simp [linMat]

private lemma linMap_injective : Function.Injective linMap := by
  intro u v huv
  have h0 : (linMap u) 0 0 = (linMap v) 0 0 := congrArg (fun M => M 0 0) huv
  have h1 : (linMap u) 0 1 = (linMap v) 0 1 := congrArg (fun M => M 0 1) huv
  simp [linMap, linMat] at h0 h1
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma linMap_charpoly (v : Fin 2 → ℝ) :
    (linMap v).charpoly = X ^ 3 - C (v 0 ^ 2 + 2 * v 1 ^ 2) * X := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply]
  simp [linMap, linMat, Fin.isValue, map_ofNat]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_370883.main := by
  refine ⟨LinearMap.range linMap, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj linMap_injective, Module.finrank_fin_fun]
  · rintro _ ⟨v, rfl⟩
    refine ⟨?_, ?_⟩
    · ext i j
      change linMat v j i = linMat v i j
      fin_cases i <;> fin_cases j <;> simp [linMat]
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, linMap, linMat]
  · rintro _ ⟨v, rfl⟩ hvne
    have hpos : 0 < v 0 ^ 2 + 2 * v 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : v 0 = 0 := by nlinarith
      have h1 : v 1 = 0 := by nlinarith
      apply hvne
      have hv0 : v = 0 := by
        ext i
        fin_cases i
        · exact h0
        · exact h1
      rw [hv0, map_zero]
    let r : ℝ := Real.sqrt (v 0 ^ 2 + 2 * v 1 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hr2 : r ^ 2 = v 0 ^ 2 + 2 * v 1 ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨-r, 0, r, by linarith, hr, ?_⟩
    rw [linMap_charpoly, ← hr2]
    simp only [C_neg, C_0, C_pow]
    ring
