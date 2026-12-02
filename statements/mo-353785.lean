import Mathlib

/-!
# The Möbius inversion formula

The question reconstructs a sine wave from square waves `s(kx)` by applying the Möbius inversion
formula to multiplicative Fourier coefficients. Formalized here: that formula for real-valued
functions: `g(n) = ∑_{d ∣ n} f(d)` for all `n > 0` if and only if
`f(n) = ∑_{xy = n} μ(x) g(y)` for all `n > 0`.

Source: https://mathoverflow.net/questions/353785
-/

namespace OMA.S_mo_353785

theorem main : ∀ f g : ℕ → ℝ, (∀ n > 0, ∑ i ∈ n.divisors, f i = g n) ↔
    ∀ n > 0, ∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * g x.2 = f n := by
  sorry

end OMA.S_mo_353785
