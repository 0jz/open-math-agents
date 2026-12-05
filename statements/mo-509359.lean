import Mathlib

/-!
# Is the one-sided concentration function of a non-negative integrable function absolutely continuous?

Source: https://mathoverflow.net/questions/509359
Credit: @bufoproover

Let g be a real-valued Lebesgue integrable function on (0, 1) that is nonnegative
almost everywhere there. For 0 ≤ δ ≤ 1, define Q_g(δ) as the supremum of the
Lebesgue integrals of g from x to x + δ over all real x with 0 ≤ x ≤ 1 - δ.
The endpoints of the windows do not affect the integrals. In Lean, g is
represented by a function on ℝ, with no conditions outside (0, 1), and only the
values of Q_g for δ in [0, 1] are used.

The source notes that Q_g is nondecreasing and continuous. The question asks
whether Q_g is absolutely continuous on the closed interval [0, 1] for every
such g. Absolute continuity is tested on finite families of subintervals with
endpoints in [0, 1] and disjoint interiors, allowing shared endpoints. The
statement below asserts the affirmative answer.
-/

namespace OMA.S_mo_509359

open MeasureTheory

noncomputable def concentration (g : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup (Set.image (fun x : ℝ => ∫ t in x..(x + δ), g t ∂volume)
    (Set.Icc 0 (1 - δ)))

theorem main :
    ∀ g : ℝ → ℝ,
      IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume →
      (∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ g t) →
      AbsolutelyContinuousOnInterval (concentration g) 0 1 := by
  sorry

end OMA.S_mo_509359
