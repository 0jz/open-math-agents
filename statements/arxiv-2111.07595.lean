import Mathlib

/-!
# $q$-Supercongruences from Gasper and Rahman's summation formula

Source: https://arxiv.org/abs/2111.07595
Credit: @bufoproover

He's first conjecture, stated as equation (1.5) in Wei's paper, is proved in
that paper. ([arxiv.org](https://arxiv.org/abs/2111.07595))

For every prime p congruent to 3 modulo 4, the rational sum of
(6k + 1) (1/2)_k^3 (1/4)_k / ((k!)^4 4^k) over the natural-number indices
k = 0 through p − 1, inclusive, is congruent to zero modulo p^4.

Here (a)_k is the rising factorial a(a + 1)⋯(a + k − 1), with (a)_0 = 1,
and 0! = 1. The congruence means that the sum in lowest terms has an
integer numerator divisible by p^4 and a positive denominator coprime to p.
-/

namespace OMA.S_arxiv_2111_07595

noncomputable def truncatedSum (p : ℕ) : ℚ :=
  Finset.sum (Finset.range p) fun k =>
    (6 * (k : ℚ) + 1) *
      (Polynomial.eval (1 / 2) (ascPochhammer ℚ k)) ^ 3 *
      Polynomial.eval (1 / 4) (ascPochhammer ℚ k) /
      ((Nat.factorial k : ℚ) ^ 4 * (4 : ℚ) ^ k)

theorem main : ∀ p : ℕ, Nat.Prime p → Nat.ModEq 4 p 3 →
    (p : ℤ) ^ 4 ∣ (truncatedSum p).num ∧ Nat.Coprime (truncatedSum p).den p := by
  sorry

end OMA.S_arxiv_2111_07595
