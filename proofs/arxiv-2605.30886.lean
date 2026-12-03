import OMAStatements.S_arxiv_2605_30886
import Mathlib
open Matrix
open scoped MatrixOrder
lemma psd_trace_mul_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hb : 0 ≤ B := hB.nonneg
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb
  rw [hX, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact (hA.mul_mul_conjTranspose_same X).trace_nonneg

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30886.main := by
  intro n Q v eig c hQ hv he hbound hc
  have hvv : (vecMulVec v v).trace = 1 := by rw [Matrix.trace_vecMulVec]; exact hv
  have hb (S : Matrix (Fin n) (Fin n) ℝ) (hs : S.PosSemidef) : (Q*S).trace ≤ eig * S.trace := by
    have hn := psd_trace_mul_nonneg hbound hs
    simpa [sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, sub_nonneg] using hn
  by_cases hp : 0 < eig
  · rw [if_pos hp]
    have hq : (Q * (c • vecMulVec v v)).trace = c * eig := by
      simp [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, he, smul_dotProduct, hv]
    refine ⟨(Matrix.posSemidef_vecMulVec_self_star v).smul hc, ?_, ?_, ?_⟩
    · simp [Matrix.trace_smul, hvv]
    · intro S hs ht
      rw [hq, mul_comm]; exact (hb S hs).trans (mul_le_mul_of_nonneg_left ht hp.le)
    · simp [Matrix.trace_smul, hvv]
  · rw [if_neg hp]
    refine ⟨Matrix.PosSemidef.zero, by simpa using hc, ?_, by simp [hp]⟩
    intro S hs ht
    simpa using (hb S hs).trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) hs.trace_nonneg)
