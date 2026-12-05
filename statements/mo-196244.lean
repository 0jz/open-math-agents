import Mathlib

/-!
# Is a locally finitely generated sheaf of modules finitely generated on sections?

Source: https://mathoverflow.net/questions/196244
Credit: @bufoproover

Let `(X, O)` be a ringed space and `F` a sheaf of left `O`-modules. The
hypothesis, expressed by `SheafOfModules.IsFiniteType`, is that every point
`a` has an open neighbourhood `U` on which there is a surjective morphism
`φ : O_U^n ⟶ F_U` for some finite rank `n`. Surjectivity in this hypothesis
means surjectivity on stalks, not on sections.

The question asks whether, at every `a`, one can choose an open neighbourhood
`U`, a rank `n`, and a single morphism `φ` that is surjective on sections
over every open `V ⊆ U`, including `U` and the empty open. In other words,
every section of `F` over `V` must lift over `V` itself. The theorem states
the proposed implication.

The restrictions to `U` are modeled on the site of opens over `U`. The
finite free sheaf is the direct sum of copies of `O_U` indexed by `Fin n`,
lifted to the module universe. The rank `n` is a natural number, including zero.
-/

namespace OMA.S_mo_196244

open CategoryTheory Opposite TopologicalSpace

noncomputable def finiteFreeOver.{u} {X : TopCat.{u}}
    (O : TopCat.Sheaf RingCat.{u} X) (U : Opens X) (n : ℕ) :
    SheafOfModules.{u} (CategoryTheory.Sheaf.over O U) :=
  SheafOfModules.free (ULift.{u} (Fin n))

theorem main : ∀ (X : TopCat) (O : TopCat.Sheaf RingCat X) (F : SheafOfModules O),
    SheafOfModules.IsFiniteType F →
      ∀ a : X, ∃ U : Opens X, a ∈ U ∧
        ∃ (n : ℕ) (φ : finiteFreeOver O U n ⟶ F.over U),
          ∀ (V : Opens X) (h : V ≤ U),
            Function.Surjective (fun s => φ.val.app (op (Over.mk (homOfLE h))) s) := by
  sorry

end OMA.S_mo_196244
