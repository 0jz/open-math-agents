import Mathlib

/-!
# Possible weakening of Robins criterion for RH

Source: https://mathoverflow.net/questions/191899
Credit: @bufoproover

Is the Riemann hypothesis equivalent to the assertion that inequality (3),
`σ(n) / (n * log (log n + γ)) < exp γ + (log n + γ) / (n * log (log n + γ))`,
holds for every natural number `n` with `log (log n) > 1`? Here `σ(n)` is
the sum of all positive divisors of `n`, including `1` and `n`, `γ` is the
Euler–Mascheroni constant, and the logarithms and divisions are over the reals.

If so, does the logical equivalence between (3) and Robin's criterion (1)
itself rule out any value of `G(n) = σ(n) / (n * log (log n))`? Following
the author's clarification, replace `σ` for this follow-up by an arbitrary
real-valued assignment `s` on the natural numbers. Assume only that the two
universal criteria for this assignment are equivalent: (1) is strict and
ranges over `n ≥ 5041`, including `5041`, while (3) ranges over
`log (log n) > 1`. An affirmative answer means that at some index in the
common range there is a real value that no assignment satisfying this
equivalence can attain as `s(n) / (n * log (log n))`. Without the equivalence
assumption every real value is possible at such an index. Neither universal
criterion is assumed true.
-/

namespace OMA.S_mo_191899

def logRange (n : ℕ) : Prop :=
  1 < Real.log (Real.log (n : ℝ))

noncomputable def normalizedValue (n : ℕ) (s : ℝ) : ℝ :=
  s / ((n : ℝ) * Real.log (Real.log (n : ℝ)))

def robinCriterion (s : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 5041 ≤ n →
    normalizedValue n (s n) < Real.exp Real.eulerMascheroniConstant

def weakenedCriterion (s : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, logRange n →
    let γ := Real.eulerMascheroniConstant
    let x := Real.log (n : ℝ) + γ
    s n / ((n : ℝ) * Real.log x) <
      Real.exp γ + x / ((n : ℝ) * Real.log x)

theorem main :
    (RiemannHypothesis ↔
      weakenedCriterion (fun n => ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ))) ∧
    (∃ n : ℕ, 5041 ≤ n ∧ logRange n ∧
      ∃ v : ℝ, ∀ s : ℕ → ℝ,
        (robinCriterion s ↔ weakenedCriterion s) → normalizedValue n (s n) ≠ v) := by
  sorry

end OMA.S_mo_191899
