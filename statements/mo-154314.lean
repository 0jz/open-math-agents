import Mathlib

/-!
# Local limit theorem for the exponential of chi-squared random variables

Source: https://mathoverflow.net/questions/154314
Credit: @bufoproover

For each positive integer `k`, let `Xₖ` have the chi-squared distribution with `k`
degrees of freedom, and put `Zₖ = (Xₖ - k) / √(2k)`. Does the density of `exp Zₖ`
converge uniformly to the standard lognormal density as `k → ∞`?

Use the gamma density `Gₖ` of shape `k / 2` and rate `1 / 2` for `Xₖ`, with zero
values on negative arguments and Mathlib's gamma density value at zero. For `x > 0`,
the density of `exp Zₖ` is `(√(2k) / x) * Gₖ(k + √(2k) * log x)`, and the
standard lognormal density is `φ(log x) / x`, where `φ` is the standard normal
density. Both densities are set to zero for `x ≤ 0`. These are fixed pointwise
versions of the Lebesgue densities.

The affirmative statement is that for every `ε > 0`, for all sufficiently large
positive integers `k`, the absolute difference of these densities is less than `ε`
at every real `x`. The supremum in the question is the ordinary supremum, not the
essential supremum.
-/

namespace OMA.S_mo_154314

noncomputable def expNormalizedChiSquarePDF (k : PNat) (x : ℝ) : ℝ :=
  let n : ℝ := ((k : ℕ) : ℝ)
  let s := Real.sqrt (2 * n)
  if 0 < x then
    (s / x) * ProbabilityTheory.gammaPDFReal (n / 2) (1 / 2) (n + s * Real.log x)
  else 0

noncomputable def standardLognormalPDF (x : ℝ) : ℝ :=
  if 0 < x then ProbabilityTheory.gaussianPDFReal 0 1 (Real.log x) / x else 0

theorem main :
    TendstoUniformly expNormalizedChiSquarePDF standardLognormalPDF Filter.atTop := by
  sorry

end OMA.S_mo_154314
