import OMAStatements.S_mo_158437

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_158437.main := by
  intro K U V W _ _ _ _ _ _ A B C D E F G H I hA hS
  set S : Matrix W W K := I - G * A⁻¹ * C
  have hA_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hS_mul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  let P11 : Matrix U U K := A⁻¹ + A⁻¹ * C * S⁻¹ * G * A⁻¹
  let P12 : Matrix U W K := -(A⁻¹ * C * S⁻¹)
  let P21 : Matrix W U K := -(S⁻¹ * G * A⁻¹)
  let P22 : Matrix W W K := S⁻¹
  let M : Matrix (U ⊕ W) (U ⊕ W) K := fromBlocks A C G I
  let P : Matrix (U ⊕ W) (U ⊕ W) K := fromBlocks P11 P12 P21 P22
  have hMP : M * P = 1 := by
    rw [show M = fromBlocks A C G I from rfl, show P = fromBlocks P11 P12 P21 P22 from rfl,
      fromBlocks_multiply, ← fromBlocks_one]
    congr 1
    · dsimp only [P11, P21]
      simp only [Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc, hA_mul, Matrix.one_mul]
      abel
    · dsimp only [P12, P22]
      simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hA_mul, Matrix.one_mul]
      abel
    · dsimp only [P11, P21]
      have hsub : (I - G * A⁻¹ * C) * S⁻¹ * G * A⁻¹ = G * A⁻¹ := by
        rw [show I - G * A⁻¹ * C = S from rfl, hS_mul, Matrix.one_mul]
      calc G * (A⁻¹ + A⁻¹ * C * S⁻¹ * G * A⁻¹) + I * -(S⁻¹ * G * A⁻¹)
          = G * A⁻¹ - (I - G * A⁻¹ * C) * S⁻¹ * G * A⁻¹ := by
            simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
            abel
        _ = G * A⁻¹ - G * A⁻¹ := by rw [hsub]
        _ = 0 := sub_self _
    · dsimp only [P12, P22]
      calc G * -(A⁻¹ * C * S⁻¹) + I * S⁻¹
          = (I - G * A⁻¹ * C) * S⁻¹ := by
            simp only [Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
            abel
        _ = S * S⁻¹ := rfl
        _ = 1 := hS_mul
  have hM_det : IsUnit M.det :=
    isUnit_iff_exists_inv.mpr ⟨P.det, by rw [← Matrix.det_mul, hMP, Matrix.det_one]⟩
  have hM_inv : M⁻¹ = P := Matrix.inv_eq_right_inv hMP
  refine ⟨hM_det, ?_⟩
  rw [show fromBlocks A C G I = M from rfl, hM_inv]
  have hprod : fromCols D F * P * fromRows B H =
      (D * P11 + F * P21) * B + (D * P12 + F * P22) * H := by
    have h1 : fromCols D F * fromBlocks P11 P12 P21 P22 =
        fromCols (D * P11 + F * P21) (D * P12 + F * P22) := by
      ext i j
      cases j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
    have h2 : fromCols (D * P11 + F * P21) (D * P12 + F * P22) * fromRows B H =
        (D * P11 + F * P21) * B + (D * P12 + F * P22) * H := by
      ext i j
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
    exact (congrArg (· * fromRows B H) h1).trans h2
  rw [hprod]
  dsimp only [P11, P12, P21, P22]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel
