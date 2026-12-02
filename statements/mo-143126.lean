import Mathlib

/-!
# complex contour integral calculation after Möbius transformation

Source: https://mathoverflow.net/questions/143126
Credit: @bufoproover

Evaluate the improper integral from 0 to ∞ of
`exp((α − i Ω β) / (1 + Ω² σ²)) / ((1 + Ω² σ²)^L * Ω)`
with respect to the real variable Ω, where α, β, σ are real and σ > 0.
The original integral does not specify a range for L; here L is real and
the positive base `1 + Ω² σ²` is raised to a real power.

The source substitutes `x = σ Ω`, splits the exponent into partial fractions,
and uses `p = −(1 − i x) / (1 + i x)` before attempting a finite binomial
expansion indexed from `k = 0` to `2L − 1`. It asks whether the arc from
−1 to 1 is counterclockwise. The stated map instead traverses the upper unit
semicircle clockwise, with Ω tending to 0 at the endpoint p = −1.

A value means a finite complex improper integral, with convergence at the
two endpoints tested separately and without regularization. There is no such
value: for every fixed real b > 0, the real part of the integral from ε to b
tends to +∞ as the positive lower cutoff ε tends to 0.
-/

namespace OMA.S_mo_143126

open MeasureTheory

theorem main :
    ∀ (α β σ L : ℝ), 0 < σ → ∀ b : ℝ, 0 < b →
      Filter.Tendsto
        (fun ε : ℝ =>
          Complex.re
            (∫ Ω in ε..b,
              let d : ℝ := 1 + Ω ^ (2 : ℕ) * σ ^ (2 : ℕ)
              Complex.exp
                  ((Complex.ofReal α - Complex.I * Complex.ofReal Ω * Complex.ofReal β) /
                    Complex.ofReal d) /
                Complex.ofReal (Real.rpow d L * Ω)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Filter.atTop := by
  sorry

end OMA.S_mo_143126
