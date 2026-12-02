import Mathlib

/-!
# Sum of Squares and Harmonic Functions

Source: https://mathoverflow.net/questions/165165
Credit: @bufoproover

Given nonnegative real numbers `a₀, …, aₖ`, is there a homogeneous real
polynomial `p` of degree `2k` in `d` variables that is a sum of squares and
has a decomposition
`p(x) = ∑_{i=0}^k cᵢ |x|^(2(k-i)) p_{2i}(x)`
with `p_{2i}(e₁) = aᵢ` for every `i = 0, …, k`? If so, how can one find
such a polynomial?

Here `d` is a positive integer, `k` is a nonnegative integer, and `e₁` is
the first coordinate vector, whose nonzero entry is at index `0` in `Fin d`.
The factor `|x|^(2(k-i))` is the `(k-i)`th power of the sum of the coordinate
squares. Each spherical harmonic is represented by its homogeneous
polynomial extension `p_{2i}`, of degree `2i`, whose sum of second formal
partial derivatives is zero.

The real coefficients `cᵢ` are chosen as part of the decomposition and may
be zero. The prescribed values are those of the unscaled `p_{2i}`, not of
the canonical Fischer components `cᵢ p_{2i}`. A sum of squares is a finite
sum of squares of real polynomials, including the empty sum, and the zero
polynomial is allowed in every homogeneous degree.
-/

namespace OMA.S_mo_165165

open scoped BigOperators

def IsHarmonic {d : ℕ} (q : MvPolynomial (Fin d) ℝ) : Prop :=
  (∑ j : Fin d, MvPolynomial.pderiv j (MvPolynomial.pderiv j q)) = 0

theorem main : ∀ (d k : ℕ) (hd : 0 < d) (a : Fin (k + 1) → ℝ),
    (∀ i, 0 ≤ a i) →
    ∃ (p : MvPolynomial (Fin d) ℝ) (c : Fin (k + 1) → ℝ)
      (h : Fin (k + 1) → MvPolynomial (Fin d) ℝ),
      p.IsHomogeneous (2 * k) ∧ IsSumSq p ∧
      p = (∑ i : Fin (k + 1),
        MvPolynomial.C (c i) *
          (MvPolynomial.psum (Fin d) ℝ 2) ^ (k - i.val) * h i) ∧
      ∀ i : Fin (k + 1),
        (h i).IsHomogeneous (2 * i.val) ∧ IsHarmonic (h i) ∧
        MvPolynomial.eval (Pi.single (⟨0, hd⟩ : Fin d) 1 : Fin d → ℝ) (h i) =
          a i := by
  sorry

end OMA.S_mo_165165
