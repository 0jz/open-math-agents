import OMAStatements.S_arxiv_2104_15128
import Mathlib

namespace OMA.S_arxiv_2104_15128

open Polynomial

private theorem main_proof : ∀ {A B ι : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B) (T N : B),
    Algebra.norm A T ^ 2 - 4 * ((normPolynomial b T N).divX.eval (-4)) =
      Algebra.norm A (T ^ 2 - 4 * N) := by
  intro A B ι _ _ _ _ _ b T N
  set P := normPolynomial b T N with hP
  have hdet_eval : ∀ r : A, P.eval r =
      (Matrix.of fun i j => r * Algebra.leftMulMatrix b N i j + Algebra.leftMulMatrix b (T ^ 2) i j).det := by
    intro r
    have hmap := RingHom.map_det (Polynomial.evalRingHom r)
      (Matrix.of fun i j => X * C (Algebra.leftMulMatrix b N i j) + C (Algebra.leftMulMatrix b (T ^ 2) i j))
    change (Polynomial.evalRingHom r) P = _
    rw [hP, normPolynomial, hmap]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply]
    ring
  have h0 : P.eval 0 = Algebra.norm A T ^ 2 := by
    rw [hdet_eval 0]
    have hm : (Matrix.of fun i j =>
        (0 : A) * Algebra.leftMulMatrix b N i j + Algebra.leftMulMatrix b (T ^ 2) i j) =
        Algebra.leftMulMatrix b (T ^ 2) := by
      ext i j; simp
    rw [hm, ← Algebra.norm_eq_matrix_det b, map_pow]
  have hm4 : P.eval (-4) = Algebra.norm A (T ^ 2 - 4 * N) := by
    rw [hdet_eval (-4)]
    have hm : (Matrix.of fun i j =>
        (-4 : A) * Algebra.leftMulMatrix b N i j + Algebra.leftMulMatrix b (T ^ 2) i j) =
        Algebra.leftMulMatrix b (T ^ 2 - 4 * N) := by
      ext i j
      have hlin : Algebra.leftMulMatrix b (T ^ 2 - 4 * N) =
          Algebra.leftMulMatrix b (T ^ 2) - (4 : A) • Algebra.leftMulMatrix b N := by
        rw [sub_eq_add_neg, map_add, map_neg, show (4 : B) * N = (4 : A) • N by
          rw [Algebra.smul_def, map_ofNat], map_smul, ← sub_eq_add_neg]
      rw [hlin, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hm, ← Algebra.norm_eq_matrix_det b]
  have hdiv : P = X * P.divX + C (P.eval 0) := by
    have := Polynomial.X_mul_divX_add P
    simpa [Polynomial.coeff_zero_eq_eval_zero] using this.symm
  have hev := congrArg (Polynomial.eval (-4)) hdiv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hev
  rw [hm4, h0] at hev
  rw [hev]
  ring

end OMA.S_arxiv_2104_15128

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_15128.main := OMA.S_arxiv_2104_15128.main_proof
