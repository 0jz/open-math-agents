import Mathlib

/-!
# Double dual of the simple module of a local algebra

Source: https://mathoverflow.net/questions/289309

Let `A` be a local Artin algebra that is not selfinjective, with simple module `S`, and let
`(-)^* = Hom_A(-, A)`. The first question asks: can `S^**` be indecomposable? (The second question,
how `S^**` can be described in general, is not a yes/no question and is not formalized.) `main`
states that the answer to the first question is yes: some such `A` has `S^**` indecomposable.

Formalization. An Artin algebra is an algebra `A` over a commutative artinian ring `R` that is
finitely generated as an `R`-module. `A` is local in the sense of `IsLocalRing` (for every `a`,
`a` or `1 - a` is a unit), and selfinjective means that `A` is injective as a left module over
itself; for Artin algebras this is equivalent to right selfinjectivity. `S` is a simple left
`A`-module (over a local ring all simple modules are isomorphic). Its dual `S^* = S →ₗ[A] A` is a
right `A`-module, that is an `Aᵐᵒᵖ`-module, by `(f r) s = f s * r`, and
`S^** = (S →ₗ[A] A) →ₗ[Aᵐᵒᵖ] A` is the left `A`-module of right module maps into `A`, with
`(a φ) f = a * φ f`. A module is indecomposable when it is nonzero and has no decomposition
`N₁ ⊕ N₂` into two nonzero submodules.

For a commutative non-selfinjective local Artin algebra `A` with residue field `k`, the socle of
`A` is `k^t` with `t ≥ 2` and `S^** ≅ k^(t²)` is decomposable, so a witness must be noncommutative.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_289309

def IsIndecomposableModule (A M : Type*) [Ring A] [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ N₁ N₂ : Submodule A M, IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥

theorem main : ∃ (R : Type) (_ : CommRing R) (_ : IsArtinianRing R) (A : Type) (_ : Ring A)
    (_ : Algebra R A) (_ : Module.Finite R A) (_ : IsLocalRing A) (S : Type)
    (_ : AddCommGroup S) (_ : Module A S),
      IsSimpleModule A S ∧ ¬ Module.Injective A A ∧
        IsIndecomposableModule A ((S →ₗ[A] A) →ₗ[Aᵐᵒᵖ] A) := by
  sorry

end OMA.S_mo_289309
