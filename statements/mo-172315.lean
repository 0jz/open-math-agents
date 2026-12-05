import Mathlib

/-!
# Small rectangle probability

Source: https://mathoverflow.net/questions/172315
Credit: @bufoproover

Let μ be a centered Gaussian measure on a real Hilbert space with covariance
eigenpairs (i⁻ᵅ, eᵢ), where α > 1 and the orthonormal eigenbasis is indexed by
i = 1, 2, …. For a radius k > 0, the question asks for a lower bound on the
largest μ-mass of a rectangle with closed coordinate intervals [−rᵢ, rᵢ].
The half-widths are nonnegative, their squares are summable, and the sum of
their squares is at most k². Thus the rectangles may touch the boundary of
the ball. The largest mass is interpreted as a supremum, without requiring
attainment.

The follow-up question asks whether, for each α > 1, this supremum is at
least a positive constant times the μ-mass of the open ball of radius k
centered at zero, with the constant independent of k. The statement takes
the affirmative answer.

In Lean, index n : ℕ represents i = n + 1. The coordinate law is the product
of the centered real Gaussian laws with variances (n + 1)⁻ᵅ. By Parseval,
the open ball corresponds to square-summable coordinate sequences whose
sum of squares is strictly less than k².
-/

namespace OMA.S_mo_172315

open MeasureTheory ProbabilityTheory

noncomputable def coordinateLaw (α : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun n : ℕ =>
    gaussianReal 0 (Real.toNNReal (Real.rpow ((n : ℝ) + 1) (-α))))

noncomputable def openBallEvent (k : ℝ) : Set (ℕ → ℝ) :=
  {x | Summable (fun n => (x n) ^ 2) ∧ (∑' n, (x n) ^ 2) < k ^ 2}

noncomputable def rectangleSup (α k : ℝ) : ENNReal :=
  ⨆ r : {r : ℕ → ℝ //
      (∀ n, 0 ≤ r n) ∧ Summable (fun n => (r n) ^ 2) ∧
        (∑' n, (r n) ^ 2) ≤ k ^ 2},
    coordinateLaw α (Set.pi Set.univ (fun n => Set.Icc (-(r.val n)) (r.val n)))

theorem main :
    ∀ α : ℝ, 1 < α →
      ∃ c : ℝ, 0 < c ∧ ∀ k : ℝ, 0 < k →
        ENNReal.ofReal c * coordinateLaw α (openBallEvent k) ≤ rectangleSup α k := by
  sorry

end OMA.S_mo_172315
