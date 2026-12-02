import Mathlib

/-!
# Conjectural growth rate for ergodic sums of logarithms

Source: https://mathoverflow.net/questions/180218
Credit: @bufoproover

Let θ and φ be real numbers in [0, 1). For each natural number n, let
Sₙ(θ, φ) be the sum of log |exp(2πi(kθ + φ)) − 1| over the integers
k from 0 through n, inclusive. The logarithm is natural and the absolute
value is the complex norm. The question is motivated by the role of upper
bounds for these sums in the expansiveness of certain algebraic actions of
the discrete Heisenberg group. Numerical experiments suggest that for
typical θ and φ the sums sometimes reach a constant times log n.

Is it true that for almost every pair (θ, φ) there is a finite, strictly
positive real number c, which may depend on the pair, such that the
limsup of Sₙ(θ, φ) / log n as n tends to infinity is c?

Almost every refers to product Lebesgue measure restricted to [0, 1) × [0, 1).
Mathlib sets log 0 = 0; this does not affect the claim since the pairs for
which a summand has zero logarithm argument lie in a countable union of
lines of measure zero. The quotient is formed in the reals and then
embedded into the extended reals for the limsup. The quotient only matters
for n ≥ 2, since the limsup ignores the values at n = 0 and n = 1.
-/

namespace OMA.S_mo_180218

open MeasureTheory

noncomputable def ergodicSum (θ φ : ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sum fun k =>
    Real.log ‖Complex.exp (Complex.ofReal (2 * Real.pi * ((k : ℝ) * θ + φ)) *
      Complex.I) - 1‖

theorem main :
    ∀ᵐ p ∂((Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)).restrict
      (Set.prod (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1))),
      ∃ c : ℝ, 0 < c ∧
        Filter.limsup
          (fun n : ℕ => Real.toEReal (ergodicSum p.1 p.2 n / Real.log (n : ℝ)))
          Filter.atTop = (c : EReal) := by
  sorry

end OMA.S_mo_180218
