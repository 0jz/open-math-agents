import OMAStatements.S_mo_98704

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_98704.main := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, Complex.I]
  refine ⟨U, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_two]
  · intro h
    have h01 := congr_fun (congr_fun h (0, 1)) (0, 1)
    simp [OMA.S_mo_98704.averaged, U, mul_apply, kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] at h01
