import Mathlib

/-!
# A324275: Numbers k for which A324274(k) is 0, i.e., starting squares in A324274 that yield a path of infinite length.

Source: https://oeis.org/A324275
Credit: @bufoproover

The board consists of all pairs `(r, c)` of nonnegative row and column
indices. Its squares are numbered by increasing `r + c`, then by increasing
`r` within each diagonal, starting with label 1 at `(0, 0)`. Thus the top
row starts `1, 2, 4, 7, 11, 16`, and the next row starts `3, 5, 8, 12, 17`.
([oeis.org](https://oeis.org/A316588))

In A324274, the starting square counts as visited. From an even label the
pawn moves one square, and from an odd label it moves exactly two squares,
in either direction along a row or column. Only the destination is tested:
it must be on the board, unvisited, and of opposite label parity. The pawn
takes the eligible destination of least label and stops if there is none.
A finite length counts all visited squares, including the start. An
infinite path makes a successful move at every finite step, and its
A324274 entry is 0. ([oeis.org](https://oeis.org/A324274))

For the known terms, starting at `a(n)` gives the initial segment of A324275
in reverse order up to and including square 2. The conjecture is that the
starting squares with infinite paths are exactly the terms of this single
sequence. ([oeis.org](https://oeis.org/A324275))

Colin Barker's conjectures of March 9, 2019 specify the sequence by the
ordinary generating function
`x*(2 + 7*x + 3*x^2 + 6*x^3 - x^5 + x^6) / ((1 - x)^3*(1 + x)^2*(1 + x^2))`,
with `a(n)` the coefficient of `x^n` for `n ≥ 1`, and by the formula
`a(n) = (5 + 7*(-1)^n + (2-2*i)*(-i)^n + (2+2*i)*i^n + (26+6*(-1)^n)*n + 18*n^2) / 16`,
where `i` is the imaginary unit. The formal statement uses the integer
recurrence
`a(n) = a(n-1) + a(n-2) - a(n-3) + a(n-4) - a(n-5) - a(n-6) + a(n-7)`
for `n > 7`, with `a(1)` through `a(7)` equal to `2, 9, 14, 27, 34, 53, 64`.
Index 0 is not a term of A324275. ([oeis.org](https://oeis.org/A324275))
-/

namespace OMA.S_oeis_a324275

abbrev Square := ℕ × ℕ

def label (p : Square) : ℕ :=
  let d := p.1 + p.2
  d * (d + 1) / 2 + p.1 + 1

def destinations (p : Square) : Finset Square :=
  let d : ℕ := if label p % 2 = 0 then 1 else 2
  let up : Finset Square := if d ≤ p.1 then {(p.1 - d, p.2)} else ∅
  let left : Finset Square := if d ≤ p.2 then {(p.1, p.2 - d)} else ∅
  ({(p.1 + d, p.2), (p.1, p.2 + d)} : Finset Square) ∪ up ∪ left

noncomputable def greedyStep (p : Square) (visited : Finset Square) : Option Square :=
  let legal := (destinations p).filter
    (fun q => q ∉ visited ∧ label q % 2 ≠ label p % 2)
  List.argmin label legal.toList

noncomputable def walk (p : Square) : ℕ → Option (Square × Finset Square)
  | 0 => some (p, {p})
  | t + 1 =>
      (walk p t).bind fun state =>
        (greedyStep state.1 state.2).map fun q => (q, insert q state.2)

def InfiniteWalk (p : Square) : Prop :=
  ∀ t : ℕ, walk p t ≠ none

def barker : ℕ → ℤ
  | 0 => 0
  | 1 => 2
  | 2 => 9
  | 3 => 14
  | 4 => 27
  | 5 => 34
  | 6 => 53
  | 7 => 64
  | n + 8 =>
      barker (n + 7) + barker (n + 6) - barker (n + 5) + barker (n + 4) -
        barker (n + 3) - barker (n + 2) + barker (n + 1)
termination_by n => n
decreasing_by all_goals omega

theorem main :
    ∀ p : Square, InfiniteWalk p ↔ ∃ n : ℕ, 1 ≤ n ∧ barker n = (label p : ℤ) := by
  sorry

end OMA.S_oeis_a324275
