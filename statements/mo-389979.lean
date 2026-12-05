import Mathlib

/-!
# Variation of the sum of absolute values of coefficients for shifted Chebyshev polynomials

Source: https://mathoverflow.net/questions/389979
Credit: @bufoproover

Let ρ be real with 0 < ρ < 1, and let k be a positive natural number.
Let Tₖ be the degree-k Chebyshev polynomial of the first kind, characterized
by Tₖ(cos θ) = cos(kθ) for every real θ. For each ε in the closed interval
[0, ρ], compose Tₖ with the affine map X ↦ 2(X + ε)/(ρ + ε) − 1, which
takes [−ε, ρ] onto [−1, 1]. Divide the resulting polynomial by the
absolute value of its evaluation at X = 1 to obtain Pₖ^ε.

The coefficient norm is the sum of the absolute values of the coefficients
of X^j for j = 0, …, k, including the constant term. The definition sums
over the support of the polynomial, omitting only zero coefficients.
The conjecture is that this norm is decreasing as a function of ε on
[0, ρ]. Here decreasing is read as nonincreasing: for any two shifts in
that interval, the larger shift has norm no greater than the smaller.
-/

namespace OMA.S_mo_389979

noncomputable def shiftedChebyshev (ρ ε : ℝ) (k : ℕ) : Polynomial ℝ :=
  let q := (Polynomial.Chebyshev.T ℝ (k : ℤ)).comp
    (Polynomial.C (2 / (ρ + ε)) * (Polynomial.X + Polynomial.C ε) - 1)
  (|q.eval 1|)⁻¹ • q

noncomputable def coefficientNorm (p : Polynomial ℝ) : ℝ :=
  p.sum (fun _ a => |a|)

theorem main :
    ∀ (ρ : ℝ), 0 < ρ → ρ < 1 → ∀ (k : ℕ), 0 < k →
      AntitoneOn (fun ε => coefficientNorm (shiftedChebyshev ρ ε k))
        (Set.Icc 0 ρ) := by
  sorry

end OMA.S_mo_389979
