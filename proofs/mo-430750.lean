import OMAStatements.S_mo_430750

open OMA.S_mo_430750

theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  refine ⟨?_, ?_⟩
  · rintro W X Y _ _ f g h ⟨_, A, B, hA, hB, hlow⟩ ⟨C, hC⟩
    refine ⟨A * C + B, fun w => ?_⟩
    have h1 := hlow (f w) (g w)
    have h2 : dist (h (f w)) (h (g w)) ≤ C := hC w
    have h3 : A * dist (h (f w)) (h (g w)) ≤ A * C :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  · refine ⟨id, fun _ => 0, fun _ => 0, ⟨1, 0, le_refl _, le_refl _, fun x y => by simp⟩,
      ⟨1, 0, le_refl _, le_refl _, fun x y => by simp⟩,
      ⟨1, 0, le_refl _, le_refl _, fun x y => by simp⟩,
      ⟨0, fun x => by simp⟩, ?_⟩
    rintro ⟨C, hC⟩
    have := hC (|C| + 1)
    simp only [id, Real.dist_eq, sub_zero] at this
    have h4 : |(|C| + 1)| = |C| + 1 := abs_of_pos (by positivity)
    rw [h4] at this
    have := le_abs_self C
    linarith
