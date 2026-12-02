import Mathlib

/-!
# Khintchine theorem - necessity of monotonicity in divergence condition

Source: https://mathoverflow.net/questions/134498
Credit: @bufoproover

Find a counterexample to the divergence part of Khintchine's theorem without
the nonincreasing hypothesis: a nonnegative real-valued function ψ on the
positive integers that is not nonincreasing and whose series from q = 1 to
infinity diverges, but whose set of φ-approximable points has Lebesgue measure
zero, where φ(q) = ψ(q)/q.

A point x in the closed interval [0,1] is φ-approximable if, for every
nonnegative integer N, there is a positive integer q > N and an integer p
such that |x - p/q| < φ(q), or equivalently |q x - p| < ψ(q).
The numerator p is unrestricted, so p/q need not be reduced. Infinitely many
solutions means unbounded denominators.
-/

namespace OMA.S_mo_134498

def approximationSet (ψ : ℕ+ → ℝ) : Set ℝ :=
  {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ N : ℕ, ∃ q : ℕ+, N < (q : ℕ) ∧
      ∃ p : ℤ, |((q : ℕ) : ℝ) * x - (p : ℝ)| < ψ q}

theorem main :
    ∃ ψ : ℕ+ → ℝ,
      (∀ q, 0 ≤ ψ q) ∧ ¬ Antitone ψ ∧ ¬ Summable ψ ∧
        MeasureTheory.volume (approximationSet ψ) = 0 := by
  sorry

end OMA.S_mo_134498
