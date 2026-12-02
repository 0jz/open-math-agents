import Mathlib

/-!
# On the minimum of σ-Brjuno functions

Source: https://arxiv.org/abs/2603.08378
Credit: @bufoproover

For real σ > 0, the σ-Brjuno function on the closed interval [0, 1]
takes the value +∞ at rational points. At an irrational point x, let
x₀ = x and xⱼ₊₁ = A(xⱼ), where A(x) is the fractional part of 1/x
and A(0) = 0. Then Bσ(x) is the sum over j = 0, 1, 2, … of
(x₀ · … · xⱼ₋₁) xⱼ^(-1/σ). The empty product is 1, and a
divergent sum has value +∞.

For each positive integer n, let ηₙ = (√(n² + 4) − n)/2 be the
Gauss-map fixed point whose continued fraction has every partial
quotient after the initial zero equal to n. ([arxiv.org](https://arxiv.org/pdf/2603.08378))

Conjecture 1.5: For every positive integer n, the global minimum of
Bσ on [0, 1] switches from ηₙ to ηₙ₊₁ at a threshold σₙ* strictly
between n − 1 and n, where the values at the two fixed points agree.
For positive σ with n − 1 ≤ σ < σₙ*, ηₙ attains the global minimum;
for σₙ* < σ ≤ n, ηₙ₊₁ attains the global minimum. Attainment means
that the value at the indicated point is no greater than the value
at any point of [0, 1].
-/

namespace OMA.S_arxiv_2603_08378

open Function

noncomputable def gauss (x : ℝ) : ℝ :=
  Int.fract x⁻¹

noncomputable def brjuno (σ x : ℝ) : ENNReal := by
  classical
  exact
    if Irrational x then
      tsum (fun j : ℕ =>
        ENNReal.ofReal
          ((Finset.prod (Finset.range j) (fun i => (gauss^[i]) x)) *
            Real.rpow ((gauss^[j]) x) (-1 / σ)))
    else ⊤

noncomputable def eta (n : ℕ) : ℝ :=
  (Real.sqrt ((n : ℝ) ^ (2 : ℕ) + 4) - (n : ℝ)) / 2

theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ c : ℝ, (n : ℝ) - 1 < c ∧ c < (n : ℝ) ∧
        brjuno c (eta n) = brjuno c (eta (n + 1)) ∧
        (∀ σ : ℝ, 0 < σ → (n : ℝ) - 1 ≤ σ → σ < c →
          IsMinOn (brjuno σ) (Set.Icc (0 : ℝ) 1) (eta n)) ∧
        (∀ σ : ℝ, 0 < σ → c < σ → σ ≤ (n : ℝ) →
          IsMinOn (brjuno σ) (Set.Icc (0 : ℝ) 1) (eta (n + 1))) := by
  sorry

end OMA.S_arxiv_2603_08378
