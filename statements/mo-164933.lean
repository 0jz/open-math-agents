import Mathlib

/-!
# Regression with correlation structure

Source: https://mathoverflow.net/questions/164933
Credit: @bufoproover

Measure heart rate and body temperature on each of `n` subjects, using the same
real `n × 2` design matrix `X` for both responses. The two columns represent sex
(male or female) and age (young or adult); no particular numerical coding is
specified. Assume `Xᵀ * X` is invertible. The separate models fit each response
by ordinary least squares with its own coefficient vector and marginal error
variance. The joint model stacks the two responses and their coefficient
vectors, uses two diagonal copies of `X` as its design, and fits by generalized
least squares.

Subjects are indexed by `Fin n`. Responses are indexed by `Fin 2`, with heart
rate first, and the two design columns are indexed by `Fin 2` in the order
given above. Stacked indices put the response first. The subjects are independent
and share a positive definite within-subject error covariance matrix `S`.
Its diagonal gives the two marginal error variances, held fixed across the
comparison. The given off-diagonal entry `ρ` is used as a covariance, as in the
displayed covariance matrix in the source. The stacked error covariance is
`S ⊗ₖ Iₙ`. The source uses centered Gaussian errors; the comparison of the
estimators and their sampling variances only uses the covariance structure.

Does accounting for the within-subject correlation change either response's
coefficient estimates or their standard errors? The answer is no: the joint
and separate estimator matrices are equal, so the estimates agree for every
stacked response vector. The marginal sampling variances also agree for every
response and coefficient, hence so do their square roots, the sampling standard
errors. This compares standard errors at the same marginal variances, not
plug-in standard errors based on different estimates of those variances.
-/

namespace OMA.S_mo_164933

open scoped Matrix Kronecker

theorem main :
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin 2) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit (Xᵀ * X) → S.PosDef →
      let I : Matrix (Fin 2) (Fin 2) ℝ := 1
      let D := I ⊗ₖ X
      let V := S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
      let G := Xᵀ * X
      let C := (Dᵀ * V⁻¹ * D)⁻¹
      (C * Dᵀ * V⁻¹ = I ⊗ₖ (G⁻¹ * Xᵀ)) ∧
        (∀ r j : Fin 2, C (r, j) (r, j) = S r r * (G⁻¹) j j) := by
  sorry

end OMA.S_mo_164933
