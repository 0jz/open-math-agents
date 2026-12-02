import Mathlib

/-!
# Concentration of sum of independent random variables

Source: https://mathoverflow.net/questions/130207
Credit: @bufoproover

Let X₁, …, Xₙ be independent, identically distributed real random variables
with mean zero and variance one. Assume a common scale K > 0 such that
Pr[|Xᵢ| > t] ≤ exp(1 − t²/K²) for every i and every real t > 0.
Here n is a positive integer, and the indices 1 through n are represented
by `Fin n`, with index zero representing the first variable.

For S = ∑ᵢ Xᵢ², the source gives the Bernstein-type upper bound
Pr[S > n + t] ≤ 2 exp(−c min(t²/(nK⁴), t/K²)) with an absolute c > 0.
For S₂ = ∑ᵢ Xᵢ⁴, the inequality S₂ ≤ S² instead gives
Pr[S₂ > u] ≤ Pr[S > √u] for u ≥ 0. Can one do better for S₂, and more
generally for sums of powers of independent sub-exponential variables?

The affirmative answer is expressed by an upper-tail bound at every real
deviation t > 0 above the mean of S₂, with right-hand side
2 exp(−c min(t²/(nK⁸), √t/K²)) for an absolute c > 0. This gives a
vanishing bound for fixed K and deviations proportional to n, where
the comparison with S gives no nontrivial Bernstein bound.

For the general question, take any positive integer power m, the same
for every summand. The independent real variables Yᵢ need not be
identically distributed. Use the sub-exponential tail convention
Pr[|Yᵢ| > s] ≤ exp(1 − s/L) for every i and real s > 0, with a common
scale bound L > 0. For every real t > 0 above the sum of the expectations
of Yᵢᵐ, the upper-tail bound is
2 exp(−cₘ min(t²/(nL²ᵐ), t^(1/m)/L)), where cₘ > 0 depends only on m.
In both statements probabilities are real-valued measures of events.
-/

namespace OMA.S_mo_130207

open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem main :
    (∃ c : ℝ, 0 < c ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ) (K : ℝ),
        0 < K →
        (∀ i, Measurable (X i)) →
        iIndepFun X μ →
        (∀ i j, IdentDistrib (X i) (X j) μ μ) →
        (∀ i, (∫ ω, X i ω ∂μ) = 0) →
        (∀ i, variance (X i) μ = 1) →
        (∀ i (s : ℝ), 0 < s →
          μ.real {ω | s < |X i ω|} ≤ Real.exp (1 - s ^ 2 / K ^ 2)) →
        ∀ t : ℝ, 0 < t →
          μ.real {ω | (n : ℝ) * moment (X ⟨0, hn⟩) 4 μ + t <
            ∑ i : Fin n, X i ω ^ 4} ≤
            2 * Real.exp (-c * min (t ^ 2 / ((n : ℝ) * K ^ 8))
              (Real.sqrt t / K ^ 2))) ∧
    (∀ m : ℕ, 0 < m →
      ∃ c : ℝ, 0 < c ∧
        ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (n : ℕ), 0 < n →
          ∀ (Y : Fin n → Ω → ℝ) (L : ℝ),
            0 < L →
            (∀ i, Measurable (Y i)) →
            iIndepFun Y μ →
            (∀ i (s : ℝ), 0 < s →
              μ.real {ω | s < |Y i ω|} ≤ Real.exp (1 - s / L)) →
            ∀ t : ℝ, 0 < t →
              μ.real {ω | (∑ i : Fin n, moment (Y i) m μ) + t <
                ∑ i : Fin n, Y i ω ^ m} ≤
                2 * Real.exp (-c * min (t ^ 2 / ((n : ℝ) * L ^ (2 * m)))
                  (Real.rpow t (1 / (m : ℝ)) / L))) := by
  sorry

end OMA.S_mo_130207
