import Mathlib

/-!
# The Hahn-Banach extension theorem with the norm preserved

The question asks which version of the Hahn-Banach theorem Cowling and Haagerup use to build a
functional `L` with `‖L‖ ≤ 1` and prescribed values, and guesses the extension theorem from a
subspace. Formalized here: that extension theorem over the reals: every continuous linear
functional on a subspace of a normed space extends to the whole space with the same norm.

Source: https://mathoverflow.net/questions/448742
-/

namespace OMA.S_mo_448742

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Subspace ℝ E) (f : StrongDual ℝ p),
    ∃ g : StrongDual ℝ E, (∀ x : p, g x = f x) ∧ ‖g‖ = ‖f‖ := by
  sorry

end OMA.S_mo_448742
