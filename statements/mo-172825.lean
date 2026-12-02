import Mathlib

/-!
# A question on existence of solutions of a linear ODE system

Source: https://mathoverflow.net/questions/172825
Credit: @bufoproover

For fixed positive real constants ε and δ, described as small without a
specified upper bound, and a fixed real constant C, determine whether there
are functions u and w satisfying, for all sufficiently large real r,

* −u''(r) / u(r) + w''(r) ≥ −C,
* −u''(r) / u(r) + (u'(r) / u(r)) w'(r) ≥ −C,

with u(r) = O(exp(−r^(2 + ε))) and
limsup as r → +∞ of |r^(−1 − δ) w(r)| > 0.

A solution consists of real-valued functions that are C² on a common open
tail (R, +∞), with u nonzero there and both inequalities holding at every
point of that tail. Values outside the tail are immaterial. Powers are real
powers, the big-O is taken as r → +∞, and the limsup is taken in the extended
reals, so it may be +∞. The statement asserts that no such solution exists.
-/

namespace OMA.S_mo_172825

theorem main :
    ∀ ε δ C : ℝ, 0 < ε → 0 < δ →
      ¬ ∃ (R : ℝ) (u w : ℝ → ℝ),
        ContDiffOn ℝ 2 u (Set.Ioi R) ∧
        ContDiffOn ℝ 2 w (Set.Ioi R) ∧
        (∀ r : ℝ, R < r →
          u r ≠ 0 ∧
          -(iteratedDeriv 2 u r / u r) + iteratedDeriv 2 w r ≥ -C ∧
          -(iteratedDeriv 2 u r / u r) + (deriv u r / u r) * deriv w r ≥ -C) ∧
        Asymptotics.IsBigO Filter.atTop u (fun r => Real.exp (-(Real.rpow r (2 + ε)))) ∧
        (0 : EReal) <
          Filter.limsup (fun r : ℝ => ((|Real.rpow r (-1 - δ) * w r| : ℝ) : EReal))
            Filter.atTop := by
  sorry

end OMA.S_mo_172825
