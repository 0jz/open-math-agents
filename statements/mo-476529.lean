import Mathlib

/-!
# Distribution class closed under convolution counterexample?

Source: https://mathoverflow.net/questions/476529
Credit: @bufoproover

Let C be the class of probability densities p on ℝ such that p(x) = p(|x|)
for every real x and x ↦ log(p(√x)) is convex on [0, ∞), including zero.
Here a density is an everywhere positive real-valued function that is
Lebesgue integrable on ℝ with integral one.

The conjecture is that for every p and q in C, their convolution is also
in C. The convolution at x is the Lebesgue integral over all t ∈ ℝ of
p(t) q(x − t). Membership is required for this pointwise convolution,
including its value at zero, not for an almost-everywhere equal substitute.
-/

namespace OMA.S_mo_476529

open MeasureTheory

def C : Set (ℝ → ℝ) :=
  {p | (∀ x : ℝ, 0 < p x) ∧
    Integrable p volume ∧
    (∫ x, p x ∂volume) = 1 ∧
    (∀ x : ℝ, p x = p (|x|)) ∧
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x => Real.log (p (Real.sqrt x)))}

theorem main :
    ∀ p q : ℝ → ℝ, p ∈ C → q ∈ C →
      MeasureTheory.convolution p q (ContinuousLinearMap.mul ℝ ℝ) volume ∈ C := by
  sorry

end OMA.S_mo_476529
