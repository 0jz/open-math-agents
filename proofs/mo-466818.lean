import OMAStatements.S_mo_466818

open OMA.S_mo_466818 in
theorem OMA.solution : type_of% @OMA.S_mo_466818.main := by
  intro A _ f
  set a := f (PresentedGroup.mk rels (FreeGroup.of 0)) with hadef
  set b := f (PresentedGroup.mk rels (FreeGroup.of 1)) with hbdef
  have rel : ∀ r ∈ rels, f (PresentedGroup.mk rels r) = 1 := fun r hr => by
    rw [PresentedGroup.one_of_mem hr, map_one]
  have ha : a ^ 2 = 1 := by
    have := rel (FreeGroup.of 0 ^ 2) (by simp [rels])
    rwa [map_pow, map_pow] at this
  have hb : b ^ 3 = 1 := by
    have := rel (FreeGroup.of 1 ^ 3) (by simp [rels])
    rwa [map_pow, map_pow] at this
  have hab : (a * b) ^ 7 = 1 := by
    have := rel ((FreeGroup.of 0 * FreeGroup.of 1) ^ 7) (by simp [rels])
    rwa [map_pow, map_mul, map_pow, map_mul] at this
  have ha7 : a ^ 7 = a := by
    rw [show 7 = 2 * 3 + 1 from rfl, pow_succ, pow_mul, ha, one_pow, one_mul]
  have hb7 : b ^ 7 = b := by
    rw [show 7 = 3 * 2 + 1 from rfl, pow_succ, pow_mul, hb, one_pow, one_mul]
  have e1 : a * b = 1 := by
    rw [mul_pow, ha7, hb7] at hab
    exact hab
  have hb1 : b = a⁻¹ := eq_inv_of_mul_eq_one_right e1
  have ha3 : a ^ 3 = 1 := by
    rw [hb1, inv_pow, inv_eq_one] at hb
    exact hb
  have ha1 : a = 1 := by
    have : a ^ 3 = a := by rw [pow_succ, ha, one_mul]
    rw [← this, ha3]
  have hb1' : b = 1 := by rw [hb1, ha1, inv_one]
  apply PresentedGroup.ext
  intro x
  fin_cases x
  · exact ha1
  · exact hb1'
