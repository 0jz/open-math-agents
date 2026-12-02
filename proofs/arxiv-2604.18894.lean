import OMAStatements.S_arxiv_2604_18894
import Mathlib

namespace OMA.S_arxiv_2604_18894

open Matrix

private lemma A_inv (x : ℝ) : (A x)⁻¹ = !![1, -x; 0, 1] := by
  have hmul : A x * !![1, -x; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  exact Matrix.inv_eq_right_inv hmul

private lemma conj_As1 (x : ℝ) : (A x)⁻¹ * As1 * A x = !![0, -2 * x - 1; 0, 2] := by
  rw [A_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, As1, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma conj_As2 (x : ℝ) : (A x)⁻¹ * As2 * A x = !![1 - x, 1 - x ^ 2; 1, 1 + x] := by
  rw [A_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, As2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma feasible_iff (x : ℝ) : Feasible x ↔ x ∈ Set.Icc (-1 : ℝ) (-1 / 2) := by
  unfold Feasible
  rw [conj_As1, conj_As2]
  constructor
  · rintro ⟨h1, h2⟩
    have ha := h1 0 1
    have hb := h2 1 1
    simp at ha hb
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
      · linarith
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · linarith

private lemma f_eq (x : ℝ) : f x = 4 + 2 * x + 2 * x ^ 2 := by
  unfold f
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply,
    A, G]
  norm_num
  ring

private lemma isDiag_iff (x : ℝ) : ((A x)ᵀ * G * A x).IsDiag ↔ x = -1 / 2 := by
  constructor
  · intro h
    have h01 := h (show (0 : Fin 2) ≠ 1 by decide)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, A, G] at h01
    norm_num at h01
    linarith
  · intro hx
    subst hx
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, A, G]
      norm_num
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, A, G]
      norm_num
    · exact absurd rfl hij

private lemma solution_aux : type_of% @OMA.S_arxiv_2604_18894.main := by
  refine ⟨fun x => ⟨conj_As1 x, conj_As2 x⟩, feasible_iff, f_eq, ?_, ?_, ?_, isDiag_iff⟩
  · refine ⟨(feasible_iff (-1)).mpr (by constructor <;> norm_num), ?_⟩
    intro x hx
    rw [feasible_iff] at hx
    rcases hx with ⟨hlo, hhi⟩
    rw [f_eq, f_eq]
    constructor
    · nlinarith
    · intro heq
      nlinarith
  · refine ⟨(feasible_iff (-1 / 2)).mpr (by constructor <;> norm_num), ?_⟩
    intro x hx
    rw [feasible_iff] at hx
    rcases hx with ⟨hlo, hhi⟩
    rw [f_eq, f_eq]
    constructor
    · nlinarith
    · intro heq
      nlinarith
  · constructor
    · rw [conj_As1]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num
    · rw [conj_As2]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num

end OMA.S_arxiv_2604_18894

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_18894.main :=
  OMA.S_arxiv_2604_18894.solution_aux
