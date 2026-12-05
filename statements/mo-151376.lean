import Mathlib

/-!
# Equivalent method for maximum likelihood estimation of covariance parameters

Source: https://mathoverflow.net/questions/151376
Credit: @bufoproover

Let m, n, and k be natural-number dimensions with m positive, and index
each dimension d by `Fin d`, starting at zero. Let X be a known real
m-by-n matrix and W a known real n-by-k matrix. To retain the stated shape
of X, take the observations to be its rows: the sample covariance is
S = XᵀX / m, and the trace term in the log-likelihood is Tr(X Ω⁻¹ Xᵀ).
This transposes the data convention used in the displayed formulas in the post.

For a real vector τ of length n and real scalars ρ and σ, the model is
Ω = (1 − ρ) diag(τ²) + ρ ττᵀ + σ² WWᵀ, where diag(τ²) has diagonal
entries τᵢ² and zero off the diagonal. The post gives no separate parameter
ranges, so admit every real triple for which Ω is positive definite, with
no additional sign or interval restrictions.

Is minimizing the squared Frobenius error ‖S − Ω‖², the sum of the
squared differences over all matrix entries, equivalent to maximizing
−m ln(det Ω) − Tr(X Ω⁻¹ Xᵀ)? State the proposed equivalence as equality
of the sets of admissible covariances attaining the two global optima.
All ties are retained, and triples giving the same covariance have the
same objective values. No rank or attainment hypothesis is imposed;
an objective that does not attain its optimum has an empty optimizer set.
-/

namespace OMA.S_mo_151376

open scoped Matrix.Norms.Frobenius

noncomputable def modelCovariances {n k : ℕ} (W : Matrix (Fin n) (Fin k) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | A.PosDef ∧
    ∃ (τ : Fin n → ℝ) (ρ σ : ℝ),
      A = (1 - ρ) • Matrix.diagonal (fun i => τ i ^ 2) +
        ρ • Matrix.vecMulVec τ τ + (σ ^ 2) • (W * W.transpose)}

noncomputable def logLikelihood {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -(m : ℝ) * Real.log A.det -
    Matrix.trace ((X * A⁻¹ : Matrix (Fin m) (Fin n) ℝ) * X.transpose)

theorem main :
    ∀ (m n k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin k) ℝ),
      0 < m →
      let C := modelCovariances W
      let S : Matrix (Fin n) (Fin n) ℝ := (m : ℝ)⁻¹ • (X.transpose * X)
      {A | A ∈ C ∧ IsMaxOn (logLikelihood X) C A} =
        {A | A ∈ C ∧ IsMinOn (fun B => ‖S - B‖ ^ (2 : ℕ)) C A} := by
  sorry

end OMA.S_mo_151376
