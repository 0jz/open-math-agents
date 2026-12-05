import Mathlib

/-!
# Characterising functions of bounded variation by their modulus of continuity

Source: https://mathoverflow.net/questions/331926
Credit: @bufoproover

For each positive integer n, let S be the Lebesgue-measurable, almost
everywhere finite real-valued functions on Euclidean ℝⁿ, with coordinates
indexed by `Fin n`. We use everywhere-finite representatives and express
measurability for the completed Lebesgue measure by `AEMeasurable`.

For f in S, x in ℝⁿ and a real tolerance e > 0, the essential modulus
M(f)(x, e) is the supremum of the real radii d ≥ 0 for which, after removing
a Lebesgue-null set from the open ball of radius d about x, every remaining
y satisfies f(y) ∈ [f(x) − e, f(x) + e]. Equivalently, the interval condition
holds for almost every y in the ball. The supremum can be +∞. Moduli are
identified up to equality almost everywhere for the product of Lebesgue
measure in x and Lebesgue measure restricted to the positive tolerances,
so the modulus does not depend on the representative of f.

Can one find a subset V of M(S) such that f has bounded variation exactly
when M(f) belongs to V? The source does not specify a global integrability
condition. Here bounded variation means finite total distributional
variation on all of ℝⁿ: f is locally integrable, and the integrals of
f times div φ are bounded above over all compactly supported C¹ vector
fields φ with pointwise Euclidean norm at most one. The divergence is
the trace of the Fréchet derivative. No global L¹ condition is imposed.

The affirmative assertion is that any two members of S with moduli equal
almost everywhere agree on bounded variation. This is equivalent to the
existence of the requested subset V.
-/

namespace OMA.S_mo_331926

open MeasureTheory

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def essentialModulus {n : ℕ} (f : E n → ℝ) (p : E n × ℝ) :
    ENNReal :=
  sSup (Set.image ENNReal.ofReal {d : ℝ | 0 ≤ d ∧
    (∀ᵐ y ∂(volume : Measure (E n)),
      y ∈ Metric.ball p.1 d → f y ∈ Set.Icc (f p.1 - p.2) (f p.1 + p.2))})

def HasBoundedVariation {n : ℕ} (f : E n → ℝ) : Prop :=
  LocallyIntegrable f volume ∧
    BddAbove {a : ℝ | ∃ φ : E n → E n,
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ x, ‖φ x‖ ≤ 1) ∧
        a = (∫ x, f x * LinearMap.trace ℝ (E n) (fderiv ℝ φ x).toLinearMap ∂volume)}

theorem main :
    ∀ n : ℕ, 0 < n → ∀ f g : E n → ℝ,
      AEMeasurable f volume → AEMeasurable g volume →
      (essentialModulus f =ᵐ[(volume : Measure (E n)).prod
        ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))] essentialModulus g) →
      (HasBoundedVariation f ↔ HasBoundedVariation g) := by
  sorry

end OMA.S_mo_331926
