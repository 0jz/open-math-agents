import Mathlib

/-!
# OEIS A363657

Source: https://oeis.org/A363657 (conjecture from S. K. Jensen, "On an extended divisor product
summatory function", 2023, Conjecture 1, linked from the OEIS entry).

`A217854(n) = (-n)^τ(n)`, the product of all divisors of `n`, positive and negative.
A363657 lists the `m` where `A217854(m)` is a record minimum: `(-m)^τ(m) < 0` and
`(-m)^τ(m) < (-k)^τ(k)` for all `0 < k < m`.

OEIS comment: "It is conjectured that if m is a term, then abs((-m)^tau(m)) <= abs((-k)^tau(k))
for some k < m."

Conventions:
- Taken literally, the OEIS comment is false for the terms `1`, `4` and `36`
  (no smaller `k` reaches `1`, `4^3 = 64` or `36^9`). Jensen's paper states the conjecture with
  exactly these three numbers excluded, so we exclude them too.
- `k` ranges over positive integers, as in the definition of the sequence (offset 1).
- Checked numerically for every term up to `2·10^8` (46 terms, the 38 OEIS ones and 8 more).
-/

namespace OMA.S_oeis_a363657

/-- `A217854(n) = (-n)^τ(n)`. -/
def a (n : ℕ) : ℤ := (-(n : ℤ)) ^ n.divisors.card

/-- `m` is a term of A363657: `a m` is negative and a strict record minimum. -/
def IsTerm (m : ℕ) : Prop := 0 < m ∧ a m < 0 ∧ ∀ k, 0 < k → k < m → a m < a k

theorem main : ∀ m : ℕ, IsTerm m → m ∉ ({1, 4, 36} : Finset ℕ) →
    ∃ k, 0 < k ∧ k < m ∧ |a m| ≤ |a k| := by
  sorry

end OMA.S_oeis_a363657
