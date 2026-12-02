import Mathlib

/-!
# Deciding whether or not an exponentially distributed random variable exists in a set via the use of a black box function

Source: https://mathoverflow.net/questions/112703
Credit: @bufoproover

There are `N` unknown exponential components, where `N` is known and
`1 ≤ N ≤ 100` as in Note 2. The components are indexed by `Fin N`, starting
at zero, and their positive rates need not be distinct. Each call to the
black box chooses a component uniformly and returns only a draw from its
exponential law. Calls are independent, so the law of the observations is
the finite product of the one-call mixture law.

The known query rate is `q > 0`. Presence means that at least one component
has rate `q`; the test concerns equality of laws, not identity of random
variables. The known gap factor satisfies `0 < w ≤ 1/2`, as in Note 2.
Under either hypothesis, every rate `r` other than `q` satisfies
`q ≤ w * r`.

Given a confidence threshold `1 - δ`, with `0 < δ < 1`, how many calls
suffice to decide presence? Put `t = log (2 * N) / (q * (1 / w - 1))` and
`p = exp (-(q * t)) / N`, using the natural logarithm. The statement gives
a sufficient count, not necessarily the least one: take `m` to be the
ceiling of `32 * log (1 / δ) / p`. A test is a measurable subset of the
observation space `Fin m → ℝ`, indexed from zero, and declares presence
exactly on that subset. The same test must have false-positive probability
at most `δ` for every admissible rate vector with the query absent, and
false-negative probability at most `δ` for every admissible rate vector
with the query present.
-/

namespace OMA.S_mo_112703

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable def oneCallLaw {N : ℕ} (rates : Fin N → ℝ) : Measure ℝ :=
  (1 / (N : ℝ≥0∞)) • (∑ i : Fin N, expMeasure (rates i))

noncomputable def sampleLaw {N : ℕ} (m : ℕ) (rates : Fin N → ℝ) :
    Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m => oneCallLaw rates)

theorem main :
    ∀ (N : ℕ), 0 < N → N ≤ 100 →
    ∀ (q w δ : ℝ), 0 < q → 0 < w → w ≤ 1 / 2 → 0 < δ → δ < 1 →
      let t := Real.log (2 * (N : ℝ)) / (q * (1 / w - 1))
      let p := Real.exp (-(q * t)) / (N : ℝ)
      let m := Nat.ceil (32 * Real.log (1 / δ) / p)
      ∃ A : Set (Fin m → ℝ), MeasurableSet A ∧
        ∀ rates : Fin N → ℝ,
          (∀ i, 0 < rates i) →
          (∀ i, rates i ≠ q → q ≤ w * rates i) →
          (((∀ i, rates i ≠ q) → sampleLaw m rates A ≤ ENNReal.ofReal δ) ∧
           ((∃ i, rates i = q) → sampleLaw m rates Aᶜ ≤ ENNReal.ofReal δ)) := by
  sorry

end OMA.S_mo_112703
