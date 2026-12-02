import OMAStatements.S_mo_369117
import Mathlib

noncomputable def OMA.U271 (t : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, t; 0, 1], by norm_num [Matrix.det_fin_two]⟩

theorem OMA.U271_add (s t : ℝ) : OMA.U271 (s + t) = OMA.U271 s * OMA.U271 t := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [OMA.U271, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem OMA.U271_zero : OMA.U271 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.U271]

theorem OMA.pow271 (k : ℕ) : ∃ a b : ℤ, (Real.sqrt 2 - 1) ^ k = a + b * Real.sqrt 2 := by
  induction k with
  | zero => exact ⟨1, 0, by simp⟩
  | succ k ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨2 * b - a, a - b, ?_⟩
    rw [pow_succ, h]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    push_cast
    linear_combination b * h2

theorem OMA.solution : type_of% @OMA.S_mo_369117.main := by
  intro ε hε
  set H := Subgroup.closure
          ({⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩,
            ⟨!![1, √2; 0, 1], by norm_num [Matrix.det_fin_two]⟩} :
            Set (Matrix.SpecialLinearGroup (Fin 2) ℝ)) with hH
  let G : AddSubgroup ℝ :=
    { carrier := {t | OMA.U271 t ∈ H}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at *
        rw [OMA.U271_add]; exact H.mul_mem ha hb
      zero_mem' := by
        simp only [Set.mem_setOf_eq]; rw [OMA.U271_zero]; exact H.one_mem
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at *
        have : OMA.U271 (-a) = (OMA.U271 a)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one, ← OMA.U271_add, neg_add_cancel, OMA.U271_zero]
        rw [this]; exact H.inv_mem ha }
  have h1 : (1 : ℝ) ∈ G := Subgroup.subset_closure (Or.inl rfl)
  have h2 : Real.sqrt 2 ∈ G := Subgroup.subset_closure (Or.inr rfl)
  have hlt : Real.sqrt 2 - 1 < 1 := by
    have : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hpos : 0 < Real.sqrt 2 - 1 := by
    have : 1 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hlt
  obtain ⟨a, b, hab⟩ := OMA.pow271 k
  have hmem : (Real.sqrt 2 - 1) ^ k ∈ G := by
    rw [hab]
    have := G.add_mem (G.zsmul_mem h1 a) (G.zsmul_mem h2 b)
    simpa [zsmul_eq_mul] using this
  have tpos : 0 < (Real.sqrt 2 - 1) ^ k := pow_pos hpos k
  refine ⟨OMA.U271 ((Real.sqrt 2 - 1) ^ k), hmem, ?_, ?_⟩
  · intro h
    have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
    simp [OMA.U271] at this
    linarith
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [OMA.U271, abs_of_pos tpos, hε, hk]
