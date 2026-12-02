import Mathlib

/-!
# The converse of Schur's lemma for semisimple representations

The question recalls the Converse Schur Lemma: if the only operators commuting with all operators of a
completely reducible representation are the multiples of the identity, then the representation is
irreducible, and asks whether it extends to direct integrals of representations. Formalized here: the
lemma itself, for a nonzero semisimple module `M` over a complex algebra `R` (a representation of a
group `G` is a module over the group algebra `ℂ[G]`): if every `R`-linear endomorphism of `M` is a
complex multiple of the identity, then `M` is a simple `R`-module.

Source: https://mathoverflow.net/questions/514910
-/

namespace OMA.S_mo_514910

theorem main : ∀ (R M : Type) [Ring R] [Algebra ℂ R] [AddCommGroup M] [Module R M] [Module ℂ M]
    [IsScalarTower ℂ R M] [IsSemisimpleModule R M] [Nontrivial M],
    (∀ f : M →ₗ[R] M, ∃ c : ℂ, ∀ x, f x = c • x) → IsSimpleModule R M := by
  sorry

end OMA.S_mo_514910
