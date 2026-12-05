import OMAStatements.S_mo_328488

open scoped Matrix BigOperators
open Matrix OMA.S_mo_328488

noncomputable def counterA : Square 2 := !![1, 2; 0, -1]
noncomputable def counterB : Square 2 := !![1, 0; -1, -1]

noncomputable def counterU (i : Fin 2) : Square 2 :=
  if i = 0 then counterA else counterB

lemma counter_phase : phase 2 = -1 := by
  unfold phase
  push_cast
  rw [show (2 : ℂ) * (Real.pi : ℂ) / 2 * Complex.I = (Real.pi : ℂ) * Complex.I by ring]
  exact Complex.exp_pi_mul_I

lemma counter_squares : counterA ^ 2 = 1 ∧ counterB ^ 2 = 1 ∧
    (counterA + counterB) ^ 2 = (2 : ℂ) • (1 : Square 2) ∧
    (counterA - counterB) ^ 2 = (2 : ℂ) • (1 : Square 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, counterA, counterB,
      Matrix.smul_apply, smul_eq_mul]

lemma counter_fourier (l : Fin 2) :
    (∑ k : Fin 2, phase 2 ^ (k.val * l.val) • counterU k) =
      if l = 0 then counterA + counterB else counterA - counterB := by
  fin_cases l <;> norm_num [counter_phase, Fin.sum_univ_two, counterU, neg_smul, sub_eq_add_neg]

lemma counter_scale_sq : (((-1 : ℂ) / (Real.sqrt 2 : ℂ)) ^ 2) * 2 = 1 := by
  have ht : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [div_pow, ht]
  norm_num

lemma counter_clock : (diagonal (fun j : Fin 2 => phase 2 ^ j.val))ᴴ =
    diagonal (fun j : Fin 2 => phase 2 ^ j.val) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.conjTranspose_apply, counter_phase, Matrix.diagonal_apply]

lemma counter_not_hermitian : counterBᴴ ≠ counterB := by
  intro h
  have h01 := congrArg (fun M : Square 2 => M 0 1) h
  norm_num [Matrix.conjTranspose_apply, counterB] at h01

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328488.main) := by
  intro h
  obtain ⟨ha, hb, hp, hm⟩ := counter_squares
  have hu (i : Fin 2) : counterU i ^ 2 = 1 := by
    by_cases hi : i = 0 <;> simp [counterU, hi, ha, hb]
  have hv (l : Fin 2) : (((-1 : ℂ) / (Real.sqrt 2 : ℂ)) •
      (∑ k : Fin 2, phase 2 ^ (k.val * l.val) • counterU k)) ^ 2 = 1 := by
    rw [counter_fourier, smul_pow]
    have hs : (if l = 0 then counterA + counterB else counterA - counterB) ^ 2 =
        (2 : ℂ) • (1 : Square 2) := by
      by_cases hl : l = 0 <;> simp [hl, hp, hm]
    rw [hs, smul_smul, counter_scale_sq, one_smul]
  obtain ⟨P, _, _, hP, _⟩ := h 2 (by omega) 1 counterU (by norm_num) hu (by
    intro l
    simpa [Complex.exp_pi_mul_I] using hv l)
  have hB : counterB = P * diagonal (fun j : Fin 2 => phase 2 ^ j.val) * Pᴴ := by
    simpa [counterU, show (⟨1, by omega⟩ : Fin 2) ≠ 0 by decide] using hP
  apply counter_not_hermitian
  rw [hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    counter_clock, mul_assoc]
