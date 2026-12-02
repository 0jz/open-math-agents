import Mathlib

/-!
# Chromatic number of spacetime

Source: https://arxiv.org/abs/2308.16885
Credit: @bufoproover

Conjecture 6. For every real ε > 0, there is a positive integer d such that
every subset A of ℤ × ℤ with upper box density strictly greater than ε
contains two points (x, y) and (x', y') satisfying
(x - x')² - (y - y')² = d² in ℤ. The same d must work for every such A.
The points are automatically distinct because d is positive.

The upper box density of A is the limsup, as the natural number n tends to
infinity, of the number of points of A in the centered box [-n, n] × [-n, n]
divided by (2n + 1)². Both endpoints are included in each integer interval,
and the quotient and limsup are taken in ℝ.
-/

namespace OMA.S_arxiv_2308_16885

noncomputable def upperBoxDensity (A : Set (ℤ × ℤ)) : ℝ :=
  Filter.limsup
    (fun n : ℕ =>
      let I : Set ℤ := Set.Icc (-(n : ℤ)) (n : ℤ)
      ((A ∩ Set.prod I I).ncard : ℝ) / (2 * (n : ℝ) + 1) ^ 2)
    Filter.atTop

theorem main :
    ∀ ε : ℝ, 0 < ε →
      ∃ d : ℤ, 0 < d ∧
        ∀ A : Set (ℤ × ℤ), ε < upperBoxDensity A →
          ∃ p q : ℤ × ℤ, p ∈ A ∧ q ∈ A ∧
            (p.1 - q.1) ^ 2 - (p.2 - q.2) ^ 2 = d ^ 2 := by
  sorry

end OMA.S_arxiv_2308_16885
