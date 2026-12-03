import OMAStatements.S_mo_438422

open OMA.S_mo_438422

theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  have hxy : 0 ≤ x * y := mul_nonneg hx.le hy.le
  have hsq : (x - y)^2 ≤ (x + y)^2 := by
    nlinarith only [hxy]
  have hdenom : 0 < 4 * t := by positivity
  have hfactor : 0 < (Real.sqrt (4 * Real.pi * t))⁻¹ := by positivity
  have hexp : Real.exp (-((x + y)^2) / (4 * t)) ≤
      Real.exp (-((x - y)^2) / (4 * t)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) hdenom.le)
  have hcompare : G t (x + y) ≤ G t (x - y) := by
    unfold G
    exact mul_le_mul_of_nonneg_left hexp hfactor.le
  have hpos : 0 < G t (x + y) := by
    unfold G
    exact mul_pos hfactor (Real.exp_pos _)
  exact ⟨sub_nonneg.mpr hcompare, sub_lt_self _ hpos⟩
