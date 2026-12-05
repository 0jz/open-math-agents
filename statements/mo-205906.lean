import Mathlib

/-!
# expectation involving normal pdf and Rayleigh distribution

Source: https://mathoverflow.net/questions/205906
Credit: @bufoproover

Calculate the definite integral
(1/(2π)) ∫₀^∞ (x² exp(−x²/σ²)/σ) (exp(−λ/(ax²+b))/√(ax²+b)) dx.
The source also asks for the expectation of X φ(λ/√(aX²+b)), where φ is
the standard normal density and X has a Rayleigh distribution with parameter σ.
The source identifies these quantities, but under the standard Rayleigh scale
convention they are different. The Rayleigh density is
(x/σ²) exp(−x²/(2σ²)) for x > 0 and zero elsewhere. In the expectation,
the normal density contributes the exponent −λ²/(2(ax²+b)) and no factor
of 1/√(ax²+b). The two quantities are evaluated separately.

The source gives no explicit parameter ranges. We use real parameters, with
σ > 0 and ax²+b > 0 for all x > 0, equivalently a,b ≥ 0 with at least one
positive. All integrals use Lebesgue measure; the endpoint x = 0 is omitted.
The displayed integral is +∞ when b = 0 and λ < 0, and is finite otherwise.
The Rayleigh expectation is finite throughout the stated domain.

The source allows numerical functions or approximations. Here the finite
values are given exactly. Write Γ(s,z;c) for the generalized upper incomplete
gamma function, the integral of t^(s−1) exp(−t−c/t) over t > z. For a,b > 0,
both evaluations use the convergent series with terms
binom(1/2,n)(−z)ⁿ Γ(p−n,z;c), indexed by n = 0, 1, 2, … .
For the displayed integral, use p = 1, z = b/(aσ²), c = λ/(aσ²), and
multiply the sum by σ exp(z)/(4π√a). For the expectation, use p = 3/2,
z = b/(2aσ²), c = λ²/(4aσ²), and multiply the sum by σ exp(z)/√π.
For a > 0 and b = 0, the finite formulas use only Γ(p,0;c) in place of
the series. For a = 0, both evaluations reduce to Gaussian moments.
-/

namespace OMA.S_mo_205906

open MeasureTheory
open scoped Classical

noncomputable def generalizedUpperGamma (s z c : ℝ) : ℝ :=
  ∫ t in Set.Ioi z, Real.rpow t (s - 1) * Real.exp (-t - c / t)

theorem main :
    ∀ a b σ lam : ℝ,
      0 < σ → 0 ≤ a → 0 ≤ b → (0 < a ∨ 0 < b) →
      let f : ℝ → ℝ := fun x =>
        (1 / (2 * Real.pi)) *
          ((x ^ 2 * Real.exp (-(x ^ 2) / σ ^ 2) / σ) *
            (Real.exp (-lam / (a * x ^ 2 + b)) / Real.sqrt (a * x ^ 2 + b)))
      let g : ℝ → ℝ := fun x =>
        x * ProbabilityTheory.gaussianPDFReal 0 1 (lam / Real.sqrt (a * x ^ 2 + b)) *
          (x / σ ^ 2 * Real.exp (-(x ^ 2) / (2 * σ ^ 2)))
      let I : ℝ := ∫ x in Set.Ioi (0 : ℝ), f x
      let E : ℝ := ∫ x in Set.Ioi (0 : ℝ), g x
      (if b = 0 ∧ lam < 0 then
        (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (f x)) = ⊤
      else
        IntegrableOn f (Set.Ioi (0 : ℝ)) ∧
          (if a = 0 then
            I = σ ^ 2 * Real.exp (-lam / b) / (8 * Real.sqrt Real.pi * Real.sqrt b)
          else
            let z := b / (a * σ ^ 2)
            let c := lam / (a * σ ^ 2)
            let k := σ * Real.exp z / (4 * Real.pi * Real.sqrt a)
            if b = 0 then
              I = k * generalizedUpperGamma 1 0 c
            else
              HasSum
                (fun n : ℕ =>
                  k * Ring.choose (1 / 2 : ℝ) n * (-z) ^ n *
                    generalizedUpperGamma (1 - (n : ℝ)) z c)
                I)) ∧
      (IntegrableOn g (Set.Ioi (0 : ℝ)) ∧
        (if a = 0 then
          E = (σ / 2) * Real.exp (-(lam ^ 2) / (2 * b))
        else
          let z := b / (2 * a * σ ^ 2)
          let c := lam ^ 2 / (4 * a * σ ^ 2)
          let k := σ * Real.exp z / Real.sqrt Real.pi
          if b = 0 then
            E = k * generalizedUpperGamma (3 / 2) 0 c
          else
            HasSum
              (fun n : ℕ =>
                k * Ring.choose (1 / 2 : ℝ) n * (-z) ^ n *
                  generalizedUpperGamma (3 / 2 - (n : ℝ)) z c)
              E)) := by
  sorry

end OMA.S_mo_205906
