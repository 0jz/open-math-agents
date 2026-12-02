import Mathlib

/-!
# Continuity of a parameter integral by dominated convergence

The question asks for an elementary proof that `F(x) = ∫_L f(x, y) dμ(y)` is continuous on a compact
space `K` for bounded separately continuous `f`, noting that sequential continuity (hence continuity
when `K` is metrizable) follows from dominated convergence. Formalized here: that dominated
convergence step, for a first-countable space `K`, a finite positive measure `μ`, and a bounded
complex-valued `f` that is continuous in `x` and measurable in `y`.

Source: https://mathoverflow.net/questions/418416
-/

namespace OMA.S_mo_418416

theorem main : ∀ (K L : Type) [TopologicalSpace K] [FirstCountableTopology K] [MeasurableSpace L]
    (μ : MeasureTheory.Measure L) [MeasureTheory.IsFiniteMeasure μ] (f : K → L → ℂ) (C : ℝ),
    (∀ x, MeasureTheory.AEStronglyMeasurable (f x) μ) → (∀ x y, ‖f x y‖ ≤ C) →
    (∀ y, Continuous fun x => f x y) → Continuous fun x => ∫ y, f x y ∂μ := by
  sorry

end OMA.S_mo_418416
