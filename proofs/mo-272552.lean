import OMAStatements.S_mo_272552

open Matrix OMA.S_mo_272552 in
theorem OMA.solution : type_of% @OMA.S_mo_272552.main := by
  have pd3 : ∀ (L : Mat 3), L.IsHermitian →
      (∀ v : Fin 3 → ℝ, 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 →
        0 < v ⬝ᵥ (L *ᵥ v)) → L.PosDef := by
    intro L hH hq
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hH, fun v hv => ?_⟩
    simp only [star_trivial]
    apply hq
    by_contra hcon
    apply hv
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    ext i; fin_cases i <;> simp [h0, h1, h2, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
  set M : Mat 3 := !![10, 1, 1; 1, 20, 1; 1, 1, 2] with hM
  set x : Fin 3 → ℝ := ![1, 0, 0] with hx
  set A : Mat 3 := !![1, 0, 0; 0, 3/5, 2/5; 0, 2/5, 3/5] with hA
  set B : Mat 3 := !![7/10, 3/10, 0; 3/10, 3/5, 1/10; 0, 1/10, 9/10] with hB
  have hMpd : M.PosDef := by
    apply pd3
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hM, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
    · intro v hv
      simp [hM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (2 * v 0 + v 2 / 2),
        sq_nonneg (2 * v 1 + v 2 / 2), sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hApd : A.PosDef := by
    apply pd3
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hA, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
    · intro v hv
      simp [hA, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
      nlinarith [sq_nonneg (v 1 + v 2), sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hBpd : B.PosDef := by
    apply pd3
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hB, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
    · intro v hv
      simp [hB, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1 + v 2), sq_nonneg (v 0),
        sq_nonneg (v 1), sq_nonneg (v 2)]
  have hAf : ∀ spd, A ∈ feasible M x spd := by
    intro spd
    refine ⟨?_, ?_, ?_, fun _ => hApd, ![10, 1, 1], ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [hA, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
    · intro j; fin_cases j <;> norm_num [hA, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
    · rw [isUnit_iff_ne_zero]; norm_num [hA, Matrix.det_fin_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
    · ext i; fin_cases i <;>
        norm_num [hA, hM, hx, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hBf : ∀ spd, B ∈ feasible M x spd := by
    intro spd
    refine ⟨?_, ?_, ?_, fun _ => hBpd, ![209/29, 218/29, 8/29], ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [hB, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
    · intro j; fin_cases j <;> norm_num [hB, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
    · rw [isUnit_iff_ne_zero]; norm_num [hB, Matrix.det_fin_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
    · ext i; fin_cases i <;>
        norm_num [hB, hM, hx, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
  refine ⟨3, M, x, ?_, hMpd, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [hM, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
  · intro i; fin_cases i <;> norm_num [hx, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
  · norm_num [hx, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
  · intro spd E _ _ C f hC heq
    have hconv : Convex ℝ (f '' C) := hC.affine_image f
    rw [heq] at hconv
    have hmid := hconv (hAf spd) (hBf spd) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    obtain ⟨-, -, -, -, y, hy, hyeq⟩ := hmid
    have e0 := congrFun hyeq 0
    have e1 := congrFun hyeq 1
    have e2 := congrFun hyeq 2
    simp [hA, hB, hM, hx, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero] at e0 e1 e2
    norm_num at e0 e1 e2
    linarith [hy 0, hy 1, hy 2]
