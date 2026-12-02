import Mathlib

/-!
# Absolutely Continuous Invariant Measures for Piecewise Convex Maps

Source: https://mathoverflow.net/questions/114059
Credit: @bufoproover

Consider a self-map f of the closed real unit interval [0, 1] such that:

1. f is strictly increasing on [0, 1/2], with f(0) = 0 and f(1/2) = 1.
2. For every x in [0, 1], f(x) = f(1 - x).
3. The right derivative of f at 0 exists and is greater than 1.
4. On each closed piece [0, 1/2] and [1/2, 1], f is convex but not strictly
   convex. On each piece the convexity inequality holds for all pairs of
   points and all real weights t in (0, 1), and equality occurs for some
   distinct pair of points and some such weight.
5. f is continuous on [0, 1].

Does every such f preserve an absolutely continuous invariant probability
measure? The affirmative statement asks for a Borel probability measure μ
on [0, 1] that is absolutely continuous with respect to Lebesgue measure on
that interval and whose pushforward by f equals μ.

For the real-valued predicates, g is obtained by projecting the real input
onto [0, 1], applying f, and taking the real value of the result. Thus g
agrees with f on [0, 1], and the derivative is taken within that interval.
-/

namespace OMA.S_mo_114059

open MeasureTheory

theorem main :
    ∀ f : unitInterval → unitInterval,
      let g : ℝ → ℝ := fun x => (f (Set.projIcc (0 : ℝ) 1 zero_le_one x) : ℝ)
      StrictMonoOn g (Set.Icc 0 (1 / 2)) →
      g 0 = 0 →
      g (1 / 2) = 1 →
      (∀ x : unitInterval, f x = f (unitInterval.symm x)) →
      (∃ d : ℝ, 1 < d ∧ HasDerivWithinAt g d unitInterval 0) →
      ConvexOn ℝ (Set.Icc 0 (1 / 2)) g →
      (¬ StrictConvexOn ℝ (Set.Icc 0 (1 / 2)) g) →
      ConvexOn ℝ (Set.Icc (1 / 2) 1) g →
      (¬ StrictConvexOn ℝ (Set.Icc (1 / 2) 1) g) →
      Continuous f →
      ∃ μ : Measure unitInterval,
        IsProbabilityMeasure μ ∧
          Measure.AbsolutelyContinuous μ volume ∧
          MeasurePreserving f μ μ := by
  sorry

end OMA.S_mo_114059
