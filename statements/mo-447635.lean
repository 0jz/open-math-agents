import Mathlib

/-!
# Dimensionality reduction preserving cyclic traces

Source: https://mathoverflow.net/questions/447635
Credit: @bufoproover

Given n real m × m matrices A₁, …, Aₙ with m much larger than n, can one
always find n real n × n matrices B₁, …, Bₙ such that the ordinary traces of
Aᵢ Aⱼ Aₖ and Bᵢ Bⱼ Bₖ are exactly equal for every ordered triple of indices
i, j, k from 1 through n, including repeated indices? Only these triple
traces must agree; no particular construction of the B matrices is required.

Here `Fin d` indexes d objects from 0 through d − 1, both for the matrix
families and for rows and columns. The dimensions n and m range over the
natural numbers, including zero. No numerical cutoff is imposed for m being
much larger than n: simultaneous zero padding preserves all triple traces,
so the claim for sufficiently large m implies the claim for every m.
-/

namespace OMA.S_mo_447635

theorem main :
    ∀ (n m : ℕ) (A : Fin n → Matrix (Fin m) (Fin m) ℝ),
      ∃ B : Fin n → Matrix (Fin n) (Fin n) ℝ,
        ∀ i j k : Fin n,
          Matrix.trace (A i * A j * A k) = Matrix.trace (B i * B j * B k) := by
  sorry

end OMA.S_mo_447635
