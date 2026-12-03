import OMAStatements.S_mo_320044

namespace OMA.P_mo_320044

theorem solution : type_of% @OMA.S_mo_320044.main := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · have h1 : (∫ t in (0 : ℝ)..(Real.pi / 2), t) = (Real.pi / 2) ^ 2 / 2 := by
      simpa using integral_id (a := (0 : ℝ)) (b := Real.pi / 2)
    rw [h1]
    field_simp [hpi]
    ring
  · have h2 : (∫ t in (0 : ℝ)..(Real.pi / 2), t ^ 2) = (Real.pi / 2) ^ 3 / 3 := by
      rw [integral_pow]
      norm_num
    rw [h2]
    field_simp [hpi]
    ring

end OMA.P_mo_320044

theorem OMA.solution : type_of% @OMA.S_mo_320044.main :=
  OMA.P_mo_320044.solution
