import OMAStatements.S_mo_328600

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_328600.main := by
  intro x y z
  have hdet : (!![x, 0; 0, x] : Matrix (Fin 2) (Fin 2) ℂ).det = x ^ 2 := by
    simp only [Matrix.det_fin_two_of, mul_zero, sub_zero, pow_two]
  refine ⟨hdet, ?_, ?_⟩
  · intro hx
    rw [hdet]
    exact pow_ne_zero 2 hx
  · constructor
    · rintro ⟨hxy, hxz⟩
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr ⟨(mul_eq_zero.mp hxy).resolve_left hx,
          (mul_eq_zero.mp hxz).resolve_left hx⟩
    · rintro (rfl | ⟨rfl, rfl⟩) <;> simp
