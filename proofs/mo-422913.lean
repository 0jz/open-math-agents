import OMAStatements.S_mo_422913
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422913.main := by
  intro X hX hX0 Y hY
  have hx : ∀ i j, X j i = - X i j := fun i j => by
    have := congrFun (congrFun hX i) j
    simpa using this
  have hy : ∀ i j, Y j i = - Y i j := fun i j => by
    have := congrFun (congrFun hY i) j
    simpa using this
  have x00 : X 0 0 = 0 := by have := hx 0 0; linarith
  have x11 : X 1 1 = 0 := by have := hx 1 1; linarith
  have x22 : X 2 2 = 0 := by have := hx 2 2; linarith
  have y00 : Y 0 0 = 0 := by have := hy 0 0; linarith
  have y11 : Y 1 1 = 0 := by have := hy 1 1; linarith
  have y22 : Y 2 2 = 0 := by have := hy 2 2; linarith
  have x10 := hx 0 1
  have x20 := hx 0 2
  have x21 := hx 1 2
  have y10 := hy 0 1
  have y20 := hy 0 2
  have y21 := hy 1 2
  constructor
  · intro h
    have e := fun i j => congrFun (congrFun h i) j
    have k1 : X 0 1 * Y 0 2 = X 0 2 * Y 0 1 := by
      have := e 1 2
      simp [Matrix.mul_apply, Fin.sum_univ_three, x00, x11, x22, y00, y11, y22, x10, x20, x21,
        y10, y20, y21] at this
      linarith
    have k2 : X 0 1 * Y 1 2 = X 1 2 * Y 0 1 := by
      have := e 0 2
      simp [Matrix.mul_apply, Fin.sum_univ_three, x00, x11, x22, y00, y11, y22, x10, x20, x21,
        y10, y20, y21] at this
      linarith
    have k3 : X 0 2 * Y 1 2 = X 1 2 * Y 0 2 := by
      have := e 0 1
      simp [Matrix.mul_apply, Fin.sum_univ_three, x00, x11, x22, y00, y11, y22, x10, x20, x21,
        y10, y20, y21] at this
      linarith
    have key : ∀ c : ℝ, Y 0 1 = c * X 0 1 → Y 0 2 = c * X 0 2 → Y 1 2 = c * X 1 2 →
        ∃ c : ℝ, Y = c • X := by
      intro c h1 h2 h3
      refine ⟨c, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [x00, x11, x22, y00, y11, y22, x10, x20, x21, y10, y20, y21, h1, h2, h3]
    by_cases ha : X 0 1 = 0
    · by_cases hb : X 0 2 = 0
      · by_cases hc : X 1 2 = 0
        · exfalso
          apply hX0
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [x00, x11, x22, x10, x20, x21, ha, hb, hc]
        · refine key (Y 1 2 / X 1 2) ?_ ?_ ?_
          · rw [div_mul_eq_mul_div, eq_div_iff hc]; linarith
          · rw [div_mul_eq_mul_div, eq_div_iff hc]; linarith
          · rw [div_mul_eq_mul_div, eq_div_iff hc]
      · refine key (Y 0 2 / X 0 2) ?_ ?_ ?_
        · rw [div_mul_eq_mul_div, eq_div_iff hb]; linarith
        · rw [div_mul_eq_mul_div, eq_div_iff hb]
        · rw [div_mul_eq_mul_div, eq_div_iff hb]; linarith
    · refine key (Y 0 1 / X 0 1) ?_ ?_ ?_
      · rw [div_mul_eq_mul_div, eq_div_iff ha]
      · rw [div_mul_eq_mul_div, eq_div_iff ha]; linarith
      · rw [div_mul_eq_mul_div, eq_div_iff ha]; linarith
  · rintro ⟨c, rfl⟩
    simp
