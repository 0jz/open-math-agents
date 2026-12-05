import Mathlib

/-!
# assumptions on local rademacher complexities

Source: https://mathoverflow.net/questions/195892
Credit: @bufoproover

Does the countable-class version of the concentration inequality cited as
Theorem 2.11 of Bousquet's 2002 thesis extend to arbitrary classes without
a replacement assumption? The question expects a negative answer. The
inequality here is the upper-tail deviation inequality, in the Bennett
and square-root forms of Bousquet's corresponding paper, rather than a
bound on the log-Laplace transform. ([mathoverflow.net](https://mathoverflow.net/questions/195892/assumptions-on-local-rademacher-complexities))

For each positive sample size `n`, the observations have common probability
law `μ` and are the coordinates of its `n`-fold product law `P`, indexed by
`Fin n` from zero through `n - 1`. The class `F` is nonempty. Each member is
a measurable, square-integrable real function of mean zero and is at most
`1` almost everywhere under `μ`, with the exceptional set allowed to depend
on the function. The parameter `σ2` is any positive upper bound on the
individual variances.

Let `Z` be the pointwise supremum over `F` of the unnormalized sums, without
absolute values, let `m` be its expectation, and put `v = n * σ2 + 2 * m`.
For every real `t ≥ 0`, the probability of `Z ≥ m + t` is bounded by
`exp (-v * h (t / v))`, where `h u = (1 + u) * log (1 + u) - u`.
The probability of `Z ≥ m + sqrt (2 * v * t) + t / 3` is bounded by
`exp (-t)`. In Lean the Bennett function `h` is `klFun` evaluated at `1 + u`.

The probabilities and expectation are ordinary ones under the completed
sample law. For the extension to hold, the supremum must therefore be
finite almost everywhere and have an integrable measurable version.
Neither of these is assumed in the unrestricted formulation. Countable
determination is a separate condition: a nonempty countable subclass of
`F` has the same empirical supremum as `F` almost everywhere under `P`.
That condition is not assumed either.
-/

namespace OMA.S_mo_195892

open MeasureTheory ProbabilityTheory
open scoped BigOperators

def bousquetDeviation.{u} (requireCountable : Prop) : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ), 0 < n →
    ∀ (F : Set (α → ℝ)), F.Nonempty →
      (requireCountable → F.Countable) →
      ∀ (σ2 : ℝ), 0 < σ2 →
        (∀ f ∈ F, Measurable f ∧ MemLp f 2 μ ∧
          (∫ x, f x ∂μ) = 0 ∧ (∀ᵐ x ∂μ, f x ≤ 1) ∧ variance f μ ≤ σ2) →
        let P : Measure (Fin n → α) := Measure.pi (fun _ : Fin n => μ)
        let sums : (Fin n → α) → Set ℝ :=
          fun x => Set.range (fun f : F => ∑ i : Fin n, f.1 (x i))
        let Z : (Fin n → α) → ℝ := fun x => sSup (sums x)
        let m : ℝ := ∫ x, Z x ∂P
        let v : ℝ := (n : ℝ) * σ2 + 2 * m
        (∀ᵐ x ∂P, BddAbove (sums x)) ∧
          Integrable Z P ∧
          ∀ t : ℝ, 0 ≤ t →
            P {x | m + t ≤ Z x} ≤
                ENNReal.ofReal (Real.exp (-(v * InformationTheory.klFun (1 + t / v)))) ∧
              P {x | m + Real.sqrt (2 * v * t) + t / 3 ≤ Z x} ≤
                ENNReal.ofReal (Real.exp (-t))

def unrestrictedBousquetExtensionFails.{u} : Prop :=
  bousquetDeviation.{u} True → ¬ bousquetDeviation.{u} False

theorem main : unrestrictedBousquetExtensionFails := by
  sorry

end OMA.S_mo_195892
