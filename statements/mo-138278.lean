import Mathlib

/-!
# A Fourier analysis-type identity arising in potential theory

Source: https://mathoverflow.net/questions/138278
Credit: @bufoproover

Suppose `f : ℂ → ℝ` is infinitely differentiable over `ℝ`, has compact support,
and has integral zero. Then the double integral of
`f(z) f(w) log(1 / |z - w|)` equals `2π` times the integral of `|f̂(p) / p|²`.

All variables range over the whole complex plane, and all integrals are Lebesgue
integrals for ordinary two-dimensional area measure. The double integral is
written with `z` integrated first. The Fourier normalization used here is the
unitary angular-frequency convention
`f̂(p) = (1 / (2π)) ∫ f(z) exp(-i ⟪z, p⟫_ℝ) d²z`,
where the inner product is the Euclidean one on `ℂ` viewed as a real plane.
The logarithm is natural, and the quotient by `p` is complex division.
Mathlib's totalized operations give zero on the diagonal `z = w` and at
`p = 0`, respectively; these null sets do not affect the integrals.
-/

namespace OMA.S_mo_138278

open MeasureTheory
open scoped ContDiff FourierTransform

noncomputable def fourierHat (f : ℂ → ℝ) (p : ℂ) : ℂ :=
  (𝓕 (fun z : ℂ => (f z : ℂ))) (((2 * Real.pi)⁻¹ : ℝ) • p) /
    (2 * (Real.pi : ℂ))

theorem main :
    ∀ f : ℂ → ℝ,
      ContDiff ℝ ∞ f →
      HasCompactSupport f →
      (∫ z : ℂ, f z) = 0 →
      (∫ w : ℂ, ∫ z : ℂ, f z * f w * Real.log (‖z - w‖⁻¹)) =
        2 * Real.pi * (∫ p : ℂ, ‖fourierHat f p / p‖ ^ 2) := by
  sorry

end OMA.S_mo_138278
