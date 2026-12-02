import OMAStatements.S_mo_288295
import Mathlib

theorem OMA.W231.aux288295 (d : ℕ) (x : Fin 2 → EuclideanSpace ℝ (Fin d)) (hx : x 0 ≠ x 1) :
    IsLeast {k : ℕ | iteratedDeriv k (fun l : ℝ => (OMA.S_mo_288295.gaussKernel x l).det) 0 ≠ 0} 1 := by
  have hc : ‖x 0 - x 1‖ ^ 2 ≠ 0 := by
    have : ‖x 0 - x 1‖ ≠ 0 := by
      rw [norm_ne_zero_iff]; exact sub_ne_zero.mpr hx
    positivity
  have hf : (fun l : ℝ => (OMA.S_mo_288295.gaussKernel x l).det) =
      fun l : ℝ => 1 - Real.exp (-(l * ‖x 0 - x 1‖ ^ 2)) * Real.exp (-(l * ‖x 0 - x 1‖ ^ 2)) := by
    funext l
    simp [OMA.S_mo_288295.gaussKernel, Matrix.det_fin_two, norm_sub_rev (x 1) (x 0)]
  rw [hf]
  constructor
  · simp only [Set.mem_ofPred_eq, iteratedDeriv_one]
    have hd : HasDerivAt (fun l : ℝ => 1 - Real.exp (-(l * ‖x 0 - x 1‖ ^ 2)) * Real.exp (-(l * ‖x 0 - x 1‖ ^ 2)))
        (0 - (Real.exp (-(0 * ‖x 0 - x 1‖ ^ 2)) * (-(1 * ‖x 0 - x 1‖ ^ 2)) * Real.exp (-(0 * ‖x 0 - x 1‖ ^ 2)) +
          Real.exp (-(0 * ‖x 0 - x 1‖ ^ 2)) * (Real.exp (-(0 * ‖x 0 - x 1‖ ^ 2)) * (-(1 * ‖x 0 - x 1‖ ^ 2))))) 0 := by
      have h1 : HasDerivAt (fun l : ℝ => Real.exp (-(l * ‖x 0 - x 1‖ ^ 2)))
          (Real.exp (-(0 * ‖x 0 - x 1‖ ^ 2)) * (-(1 * ‖x 0 - x 1‖ ^ 2))) 0 :=
        (((hasDerivAt_id (0:ℝ)).mul_const _).neg).exp
      exact (hasDerivAt_const _ _).sub (h1.mul h1)
    rw [hd.deriv]
    simp only [zero_mul, neg_zero, Real.exp_zero]
    intro h
    apply hc
    linarith
  · intro k hk
    by_contra hlt
    have : k = 0 := by omega
    subst this
    apply hk
    simp

theorem OMA.solution : type_of% @OMA.S_mo_288295.main := OMA.W231.aux288295
