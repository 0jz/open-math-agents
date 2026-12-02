import OMAStatements.S_mo_460923
import Mathlib

namespace OMA.W230_460923

open Polynomial

noncomputable def rr (τ : ℝ) : ℝ := (τ + Real.sqrt (τ ^ 2 - 4)) / 2

lemma key (B : Matrix (Fin 2) (Fin 2) ℝ) (τ : ℝ) (hτ : B.trace = τ) (hd : B.det = 1)
    (h2 : 2 ≤ τ) :
    (B.charpoly.roots.map (fun t => (Real.log t) ^ 2)).sum = 2 * Real.log (rr τ) ^ 2 := by
  set s := (τ - Real.sqrt (τ ^ 2 - 4)) / 2 with hs
  have hsq : Real.sqrt (τ ^ 2 - 4) ^ 2 = τ ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hrs : rr τ * s = 1 := by unfold rr; rw [hs]; nlinarith
  have hcp : B.charpoly = (X - C (rr τ)) * (X - C s) := by
    rw [Matrix.charpoly_fin_two, hτ, hd]
    have e1 : τ = rr τ + s := by unfold rr; rw [hs]; ring
    conv_lhs => rw [e1, ← hrs]
    simp only [map_add, map_mul]; ring
  have hne : (X - C (rr τ)) * (X - C s) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  rw [hcp, roots_mul hne, roots_X_sub_C, roots_X_sub_C]
  have hsr : s = (rr τ)⁻¹ := eq_inv_of_mul_eq_one_right hrs
  simp [hsr, Real.log_inv]
  ring

lemma rr_ge_one (τ : ℝ) (h2 : 2 ≤ τ) : 1 ≤ rr τ := by
  unfold rr
  have := Real.sqrt_nonneg (τ ^ 2 - 4)
  linarith

end OMA.W230_460923

open OMA.W230_460923 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460923.main) := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1 / 2]
  let Mi : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 2]
  have hMd : M = Matrix.diagonal ![2, 1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hMi : M⁻¹ = Mi := by
    apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, Mi, Matrix.mul_fin_two]
  have hA : A.det = 1 := by simp [A, Matrix.det_fin_two]
  have hM : OMA.S_mo_460923.InSymmetricSpace M := by
    refine ⟨?_, ?_⟩
    · rw [hMd, Matrix.posDef_diagonal_iff]
      intro i; fin_cases i <;> norm_num
    · simp [M, Matrix.det_fin_two]
  have hAT : A.transpose = !![1, 0; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h1 := h 2 A M hA hM
  unfold OMA.S_mo_460923.distance at h1
  rw [hMi, inv_one, one_mul, Matrix.mul_one] at h1
  have eI := key (A * A.transpose) 3
    (by rw [hAT]; simp [A, Matrix.trace_fin_two]; norm_num)
    (by rw [hAT]; simp [A, Matrix.det_fin_two]) (by norm_num)
  have eM := key (Mi * (A * M * A.transpose)) (9 / 4)
    (by rw [hAT]; simp [A, M, Mi, Matrix.trace_fin_two]; norm_num)
    (by rw [hAT]; simp [A, M, Mi, Matrix.det_fin_two]; norm_num) (by norm_num)
  rw [eI, eM] at h1
  have hlt : rr (9 / 4) < rr 3 := by
    unfold rr
    have h5 : 2 ≤ Real.sqrt (3 ^ 2 - 4) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h17 : Real.sqrt ((9 / 4) ^ 2 - 4) ≤ 2 := by
      have e : (2:ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      rw [e]; exact Real.sqrt_le_sqrt (by norm_num)
    norm_num at h5 h17 ⊢
    linarith
  have h0 := rr_ge_one (9 / 4) (by norm_num)
  have hl1 : 0 ≤ Real.log (rr (9 / 4)) := Real.log_nonneg h0
  have hl2 : Real.log (rr (9 / 4)) < Real.log (rr 3) :=
    Real.log_lt_log (by linarith) hlt
  have hsq : 2 * Real.log (rr (9 / 4)) ^ 2 < 2 * Real.log (rr 3) ^ 2 := by nlinarith
  have := Real.sqrt_lt_sqrt (by positivity) hsq
  linarith

