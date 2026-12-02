import Mathlib

/-!
# Expectation of ratio of functions of i.i.d. Bernoullis: a concentration question

Source: https://mathoverflow.net/questions/182290
Credit: @bufoproover

Fix a real probability `0 < p < 1`, independent of `n`. Let `X` be the adjacency
matrix of a `G(n,p)` random graph: the entries `X i j` with `i < j` are
independent Bernoulli variables of parameter `p`, `X j i = X i j`, and the
diagonal entries are zero.

Let `A_n` be the sum of `X i j * X i a * X b j * X c d` over `i,j,a,b,c,d`
minus the sum of `X i j * X i k * X a b * X a c` over `i,j,k,a,b,c`.
Let `B_n` be the sum of `X i j * X i a * X i b * X c d` over `i,j,a,b,c,d`
minus that same second sum. Every sum index independently ranges from `1`
through `n`, with repetitions allowed. In Lean these vertices are represented
by `Fin n`, with label `i + 1` for the index of value `i`.

The question is whether, as `n` tends to infinity,
`E[A_n / B_n | B_n ≠ 0] = E[A_n] / E[B_n] + o(1)`, with unconditional
expectations on the right. The error is additive. The left side is integrated
against the law restricted to `B_n ≠ 0` and normalized by the probability of
that event. Lean real division is zero at a zero denominator; values on
`B_n = 0` do not contribute to the conditional integral. The statement
requires that the conditioning event have positive probability and that
`E[B_n]` be nonzero for all sufficiently large `n`.
-/

namespace OMA.S_mo_182290

open Filter MeasureTheory
open scoped BigOperators Topology

noncomputable def X {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact G.adjMatrix ℝ

noncomputable def commonTerm {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  let x := X G
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
    x i j * x i k * x a b * x a c

noncomputable def A (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  let x := X G
  (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
    x i j * x i a * x b j * x c d) - commonTerm G

noncomputable def B (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  let x := X G
  (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
    x i j * x i a * x i b * x c d) - commonTerm G

def nonzeroEvent (n : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | B n G ≠ 0}

noncomputable def mean (n : ℕ) (p : unitInterval) (f : SimpleGraph (Fin n) → ℝ) : ℝ :=
  ∫ G, f G ∂(SimpleGraph.binomialRandom (Fin n) p)

noncomputable def conditionalRatioMean (n : ℕ) (p : unitInterval) : ℝ :=
  ∫ G, A n G / B n G
    ∂(ProbabilityTheory.cond (SimpleGraph.binomialRandom (Fin n) p) (nonzeroEvent n))

theorem main :
    ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
      (∀ᶠ n : ℕ in atTop,
        0 < SimpleGraph.binomialRandom (Fin n) p (nonzeroEvent n) ∧
          mean n p (B n) ≠ 0) ∧
      Tendsto
        (fun n : ℕ => conditionalRatioMean n p - mean n p (A n) / mean n p (B n))
        atTop (𝓝 0) := by
  sorry

end OMA.S_mo_182290
