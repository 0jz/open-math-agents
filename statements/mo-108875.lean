import Mathlib

/-!
# Calculating a specific joint probability involving sums of binomial distributions

Source: https://mathoverflow.net/questions/108875
Credit: @bufoproover

Fix a nonnegative integer `k` and choose `x` uniformly from `0, …, 2k`.
Given `x`, flip a fair coin independently `x` times for diagonal steps,
`2k + 1 - x` times for right steps, and `2k + 1 - x` times for upward steps.
Each head gives one step of the corresponding kind. A diagonal step counts
once in each direction.

For every allowed value of `x`, is the probability, conditional on that value,
of taking at most `k` steps horizontally and at most `k` steps vertically
bounded above by `(1/4) * (1 + x/(2k + 1))`?

The affirmative statement uses Boolean strings indexed from zero, with `true`
denoting heads. At fixed `x`, the probability is the number of triples of
strings satisfying both step limits divided by the total number of triples;
it is not averaged over `x`.
-/

namespace OMA.S_mo_108875

abbrev Outcomes (k x : ℕ) : Type :=
  (Fin x → Bool) × (Fin (2 * k + 1 - x) → Bool) × (Fin (2 * k + 1 - x) → Bool)

def heads {n : ℕ} (s : Fin n → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => s i = true)).card

def jointProbability (k x : ℕ) : ℚ :=
  (((Finset.univ : Finset (Outcomes k x)).filter (fun t =>
    heads t.1 + heads t.2.1 ≤ k ∧ heads t.1 + heads t.2.2 ≤ k)).card : ℚ) /
    (Fintype.card (Outcomes k x) : ℚ)

theorem main : ∀ k x : ℕ, x ≤ 2 * k →
    jointProbability k x ≤ (1 / 4 : ℚ) * (1 + (x : ℚ) / (2 * (k : ℚ) + 1)) := by
  sorry

end OMA.S_mo_108875
