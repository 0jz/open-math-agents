import Mathlib

/-!
# Is the free abelian group on an affine scheme represented by an ind-scheme?

Source: https://mathoverflow.net/questions/123694
Credit: @bufoproover

Let `X` be an affine scheme of finite type over `ℂ`. Can the elements of the
free abelian group on `X(ℂ)` be identified with the `ℂ`-points of an ind-scheme
`𝒳` over `ℂ` so that, for every `n` and `m`, the map sending
`(x₁, …, xₙ, y₁, …, yₘ)` to `∑ xᵢ - ∑ yⱼ` lifts to a morphism
`Xⁿ × Xᵐ → 𝒳`?

Here `n` and `m` range independently over the nonnegative integers. The two
blocks of coordinates are indexed by `Fin n` and `Fin m`, and their disjoint
union indexes the product over `Spec ℂ`. A zeroth power is `Spec ℂ`, and an
empty sum is zero. The summands are the generators indexed by the indicated
points, with repeated points counted with multiplicity.

An ind-scheme means a small filtered colimit of representable presheaves on
schemes over `Spec ℂ`, with closed immersions as transition maps. Its stages
need not be affine or of finite type. A `ℂ`-point is evaluation at `Spec ℂ`
with its identity structure map. The identification is a bijection of sets,
not a requirement that `𝒳` carry a group structure. A lift is a natural
transformation from the presheaf represented by `Xⁿ × Xᵐ` to `𝒳` whose
evaluation on `ℂ`-points gives the signed sum under that bijection.
-/

namespace OMA.S_mo_123694

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators

noncomputable def complexSpec : Scheme.{0} :=
  Scheme.Spec.obj (Opposite.op (CommRingCat.of ℂ))

abbrev ComplexScheme := Over complexSpec

noncomputable def complexPoint : ComplexScheme :=
  Over.mk (𝟙 complexSpec)

abbrev ComplexPoints (X : ComplexScheme) : Type :=
  complexPoint ⟶ X

noncomputable def tupleScheme (X : ComplexScheme) (n m : ℕ) : ComplexScheme :=
  ∏ᶜ (fun _ : Fin n ⊕ Fin m => X)

noncomputable def signedSum (X : ComplexScheme) (n m : ℕ)
    (p : ComplexPoints (tupleScheme X n m)) :
    FreeAbelianGroup (ComplexPoints X) :=
  (∑ i : Fin n, FreeAbelianGroup.of
    (p ≫ Pi.π (fun _ : Fin n ⊕ Fin m => X) (Sum.inl i))) -
  (∑ j : Fin m, FreeAbelianGroup.of
    (p ≫ Pi.π (fun _ : Fin n ⊕ Fin m => X) (Sum.inr j)))

def IsIndScheme (A : ComplexSchemeᵒᵖ ⥤ Type) : Prop :=
  ∃ P : IndObjectPresentation A,
    letI : SmallCategory P.I := P.ℐ
    ∀ ⦃i j : P.I⦄ (f : i ⟶ j),
      IsClosedImmersion ((Over.forget complexSpec).map (P.F.map f))

theorem main :
    ∀ (X : ComplexScheme), IsAffine X.left →
      LocallyOfFiniteType X.hom → QuasiCompact X.hom →
      ∃ (A : ComplexSchemeᵒᵖ ⥤ Type)
        (e : A.obj (Opposite.op complexPoint) ≃ FreeAbelianGroup (ComplexPoints X)),
        IsIndScheme A ∧
          ∀ n m : ℕ, ∃ lift : yoneda.obj (tupleScheme X n m) ⟶ A,
            ∀ p : ComplexPoints (tupleScheme X n m),
              e (lift.app (Opposite.op complexPoint) p) = signedSum X n m p := by
  sorry

end OMA.S_mo_123694
