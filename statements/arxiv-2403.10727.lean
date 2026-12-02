import Mathlib

/-!
# Gorenstein projective precovers over arbitrary rings

Source: https://arxiv.org/abs/2403.10727

Let `R` be an associative ring with identity. A left `R`-module `M` is Gorenstein projective if
there is an exact complex of projective left `R`-modules `⋯ → P (-1) → P 0 → P 1 → ⋯` which stays
exact after applying `Hom_R(-, Q)` for every projective left `R`-module `Q`, and `M` is isomorphic
to the kernel of `P 0 → P 1`. A Gorenstein projective precover of a module `M` is a homomorphism
`f : G → M` with `G` Gorenstein projective such that every homomorphism `G' → M` from a
Gorenstein projective module `G'` factors through `f`.

V. Becerril (Some Remarks on Gorenstein Projective Precovers, arXiv:2403.10727, revised 2025)
writes that the existence of Gorenstein projective precovers over arbitrary rings is an open
question, and proves their existence for several classes of rings. They are classically known to
exist over Iwanaga-Gorenstein rings (Enochs-Jenda), and S. Cox (Approximation Theory and
Elementary Submodels, arXiv:2405.19634) lists the question for arbitrary rings as open in ZFC,
with positive answers known only for special classes of rings or under large cardinal
assumptions.

**Question.** Does every left module over every ring have a Gorenstein projective precover?

`main` states yes.

Formalization. Rings and modules live in `Type`. In `IsGorensteinProjective R M` the complex is a
`ℤ`-indexed family `P` of projective modules with differentials `d i : P i →ₗ[R] P (i + 1)`.
Exactness says `range (d i) = ker (d (i + 1))`. Exactness of `Hom_R(-, Q)` at `Hom_R(P (i + 1), Q)`
says that every `φ : P (i + 1) →ₗ[R] Q` with `φ ∘ d i = 0` has the form `ψ ∘ d (i + 1)`. The module
`M` is isomorphic to `ker (d 0)`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_arxiv_2403_10727

def IsGorensteinProjective (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] :
    Prop :=
  ∃ (P : ℤ → Type) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module R (P i))
    (_ : ∀ i, Module.Projective R (P i)) (d : ∀ i, P i →ₗ[R] P (i + 1)),
    (∀ i, LinearMap.range (d i) = LinearMap.ker (d (i + 1))) ∧
    (∀ (Q : Type) [AddCommGroup Q] [Module R Q] [Module.Projective R Q] (i : ℤ)
        (φ : P (i + 1) →ₗ[R] Q), φ ∘ₗ d i = 0 →
        ∃ ψ : P (i + 1 + 1) →ₗ[R] Q, φ = ψ ∘ₗ d (i + 1)) ∧
    Nonempty (M ≃ₗ[R] LinearMap.ker (d 0))

theorem main : ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M],
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Module R G) (f : G →ₗ[R] M),
      IsGorensteinProjective R G ∧
      ∀ (G' : Type) [AddCommGroup G'] [Module R G'], IsGorensteinProjective R G' →
        ∀ g : G' →ₗ[R] M, ∃ h : G' →ₗ[R] G, f ∘ₗ h = g := by
  sorry

end OMA.S_arxiv_2403_10727
