import Mathlib

/-!
# Lower bound on coefficients in hermite transform of Tanh

Source: https://mathoverflow.net/questions/342097
Credit: @bufoproover

Let μ be the Gaussian probability measure on ℝ with mean zero and variance
one. For each k = 0, 1, 2, …, let He_k be the probabilists' Hermite
polynomial of degree k divided by √(k!). Let a_k be the coefficient of
He_k in the L²(ℝ, μ) expansion of tanh. Thus a_k is the integral of
He_k(x) tanh(x) against μ over all of ℝ. The extra factor exp(-x²/2)
in the displayed integral is omitted because μ already supplies the
Gaussian weight.

The source asks for a non-asymptotic lower bound on every nonzero
coefficient and asks how dense the indices meeting the Boyd threshold
are. For the first question, for which the source specifies no rate,
the proposed bound is |a_k| ≥ A exp(-B k) with positive constants A and
B independent of k, for every k with a_k ≠ 0 and with no lower cutoff
on k.

For the density question, for every real ε > 0, the proposed answer is
that there are positive constants c and d, allowed to depend on ε but
not on k, such that the indices satisfying
|a_k| ≥ c exp(-d k^(1/2 + ε)) have natural density 1/2 among all
indices. This threshold is separate from the bound for all nonzero
coefficients. The power at k = 0 is zero. Natural density counts
qualifying indices 0 ≤ k < N, divides by N, and takes the limit as N
tends to infinity through the natural numbers. The quotient at N = 0
is set to zero.
-/

namespace OMA.S_mo_342097

open MeasureTheory

noncomputable def normalizedHermite (k : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (Polynomial.hermite k) / Real.sqrt (k.factorial : ℝ)

noncomputable def tanhCoeff (k : ℕ) : ℝ :=
  ∫ x : ℝ, normalizedHermite k x * Real.tanh x ∂(ProbabilityTheory.gaussianReal 0 1)

noncomputable def countBelow (p : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter p).card

theorem main :
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ k : ℕ, tanhCoeff k ≠ 0 →
        A * Real.exp (-(B * (k : ℝ))) ≤ |tanhCoeff k|) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
        Filter.Tendsto
          (fun N : ℕ =>
            (countBelow
              (fun k : ℕ =>
                c * Real.exp (-(d * Real.rpow (k : ℝ) (1 / 2 + ε))) ≤
                  |tanhCoeff k|) N : ℝ) / (N : ℝ))
          Filter.atTop (nhds (1 / 2 : ℝ))) := by
  sorry

end OMA.S_mo_342097
