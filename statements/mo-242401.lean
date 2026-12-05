import Mathlib

/-!
# An inequality involving the Mahler measure and the discriminant of a polynomial

Source: https://mathoverflow.net/questions/242401
Credit: @bufoproover

Let `F(x,y) = a₀ ∏ᵢ (x - αᵢ y)` be a binary form of degree `d ≥ 2`,
where `a₀ ≠ 0` and `a₀` and the `αᵢ` are complex. No integrality
condition is imposed on the coefficients of `F`. The factors indexed
from `1` through `d` in the source are indexed by `Fin d` in Lean.
Assume that the discriminant `D(F)` is nonzero. It is the discriminant
of `F(X,1)`, namely `a₀^(2d-2)` times the product of `(αᵢ - αⱼ)^2`
over all `i < j`.

The Mahler measure `M(F)` is `|a₀| ∏ᵢ max(1, |αᵢ|)`, with complex
absolute values taken to be moduli. For an integer matrix `A` with rows
`(a,b)` and `(c,e)`, set `F_A(x,y) = F(ax + by, cx + ey)`.
Use the Mahler measure of `F_A(X,1)` for `M(F_A)`: each transformed
linear factor `uX + v` contributes `max(|u|, |v|)`, including when
`u = 0` and the original transformed factor is proportional to `y`.
Let `M₀(F)` be the real infimum of these measures over `GL₂(ℤ)`, allowing
determinant `1` or `-1`.

Mahler's upper bound is `|D(F)| ≤ d^d M₀(F)^(2d-2)` (Michigan Math. J.
11, 257–262, 1964). The source asks whether there is a lower bound of
the same power-law form. The affirmative statement is that for each
degree `d ≥ 2` there are positive real constants `c₀` and `c₁`, depending
only on `d`, such that `c₀ M₀(F)^c₁ ≤ |D(F)|` for every such form.
-/

namespace OMA.S_mo_242401

open scoped BigOperators

noncomputable def transformedPolynomial {d : ℕ} (a₀ : ℂ) (α : Fin d → ℂ)
    (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Polynomial ℂ :=
  let B : Matrix (Fin 2) (Fin 2) ℤ := A.val
  Polynomial.C a₀ *
    (∏ i : Fin d,
      (Polynomial.C ((↑(B 0 0) : ℂ) - α i * (↑(B 1 0) : ℂ)) * Polynomial.X +
        Polynomial.C ((↑(B 0 1) : ℂ) - α i * (↑(B 1 1) : ℂ))))

noncomputable def reducedMahlerMeasure {d : ℕ} (a₀ : ℂ) (α : Fin d → ℂ) : ℝ :=
  ⨅ A : Matrix.GeneralLinearGroup (Fin 2) ℤ, (transformedPolynomial a₀ α A).mahlerMeasure

theorem main :
    ∀ d : ℕ, 2 ≤ d →
      ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
        ∀ (a₀ : ℂ) (α : Fin d → ℂ), a₀ ≠ 0 →
          let D := (transformedPolynomial a₀ α 1).discr
          D ≠ 0 → c₀ * Real.rpow (reducedMahlerMeasure a₀ α) c₁ ≤ ‖D‖ := by
  sorry

end OMA.S_mo_242401
