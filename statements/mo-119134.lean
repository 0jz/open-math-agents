import Mathlib

/-!
# Are numbers $h_{r,s} = \sum_{k} P(r;s;k) \frac{1}{n^{2k}} \bigg(1-\frac{1}{n}\bigg)^{n-2k}$ irrational?

Source: https://mathoverflow.net/questions/119134
Credit: @bufoproover

Fix nonnegative integers $r$ and $s$. Start with $n=2m$ coins, of which
$m+r$ show heads and $m-r$ show tails, and independently flip each coin
with probability $1/n$. The desired outcome is to finish with exactly $s$
more heads than at the start. Thus, if $k$ heads are flipped, exactly
$k+s$ tails must be flipped.

For $m>0$ and $r+s\le m$, sum over $0\le k\le m-r-s$, inclusive. The
summand is $\binom{m+r}{k}\binom{m-r}{k+s} n^{-(2k+s)}
(1-1/n)^{n-2k-s}$. The exponents count the flipped and unflipped coins,
as in the body of the post, rather than omitting $s$ as in the title.
The sequence is set to zero at the finitely many other indices; $r$ and
$s$ remain fixed as $m$ tends to infinity.

Do these probabilities converge to irrational numbers $h_{r,s}$? The
post also asks for a general expression for the limits. The expression
asserted here is $e^{-1}\sum_{k=0}^{\infty}1/(2^{2k+s}k!(k+s)!)$,
which is independent of $r$.
-/

namespace OMA.S_mo_119134

open scoped BigOperators

noncomputable def flipProbability (r s m : ℕ) : ℝ :=
  if 0 < m ∧ r + s ≤ m then
    let n : ℕ := 2 * m
    ∑ k ∈ Finset.range (m - r - s + 1),
      ((Nat.choose (m + r) k : ℝ) * (Nat.choose (m - r) (k + s) : ℝ)) /
        (n : ℝ) ^ (2 * k + s) *
        (1 - 1 / (n : ℝ)) ^ (n - (2 * k + s))
  else 0

noncomputable def limitValue (s : ℕ) : ℝ :=
  Real.exp (-1) *
    (∑' k : ℕ, 1 / ((2 : ℝ) ^ (2 * k + s) *
      (Nat.factorial k : ℝ) * (Nat.factorial (k + s) : ℝ)))

theorem main :
    ∀ r s : ℕ,
      Filter.Tendsto (flipProbability r s) Filter.atTop (nhds (limitValue s)) ∧
        Irrational (limitValue s) := by
  sorry

end OMA.S_mo_119134
