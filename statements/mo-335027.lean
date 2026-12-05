import Mathlib

/-!
# Bound on difference of log of unitary matrices

Source: https://mathoverflow.net/questions/335027
Credit: @bufoproover

Do there exist a constant `C > 0` and a threshold `ε₀ > 0`, both independent
of the matrix dimension, such that for every `0 < ε < ε₀` and every pair
of complex unitary matrices `u` and `v` of the same size with `‖u - v‖ < ε`,
one can choose a common logarithm branch with `‖log u - log v‖ < C * ε`?

The row and column index type is `Fin n` for any natural number `n`, and
both norms are Euclidean operator norms. As in the clarified question, the
branch may depend on the pair. A branch centered at a real angle `θ` uses
the argument interval `(θ - π, θ + π)`. Its cut meets the unit circle at
`-exp(iθ)`, which must avoid both spectra. No spectral gap of prescribed
width is required.

The matrix logarithm is the spectral logarithm: interpolate the scalar
branch on the distinct eigenvalues and evaluate the resulting polynomial
at the matrix. For a unitary matrix this applies the scalar branch on each
eigenspace.
-/

namespace OMA.S_mo_335027

open scoped Matrix.Norms.L2Operator

noncomputable def branchLog {n : ℕ} (θ : ℝ) (u : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := by
  classical
  let w : ℂ := (θ : ℂ) * Complex.I
  exact Polynomial.aeval u
    (Lagrange.interpolate u.charpoly.roots.toFinset id
      (fun z : ℂ => Complex.log (Complex.exp (-w) * z) + w))

theorem main :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∀ (n : ℕ) (u v : Matrix (Fin n) (Fin n) ℂ),
          u ∈ Matrix.unitaryGroup (Fin n) ℂ →
          v ∈ Matrix.unitaryGroup (Fin n) ℂ →
          ‖u - v‖ < ε →
          ∃ θ : ℝ,
            let cut := -Complex.exp ((θ : ℂ) * Complex.I)
            cut ∉ spectrum ℂ u ∧ cut ∉ spectrum ℂ v ∧
              ‖branchLog θ u - branchLog θ v‖ < C * ε := by
  sorry

end OMA.S_mo_335027
