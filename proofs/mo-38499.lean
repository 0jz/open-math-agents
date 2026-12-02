import OMAStatements.S_mo_38499
import Mathlib

universe u

theorem OMA.W229.aux.{v} :
    ∀ (X : TopCat.{v}) (F G : TopCat.Sheaf (Type v) X) (φ : F ⟶ G), CategoryTheory.Mono φ →
      ∀ x : X, Function.Injective ((TopCat.Presheaf.stalkFunctor (Type v) x).map φ.1) := by
  intro X F G φ hφ x
  have := TopCat.Presheaf.stalk_mono_of_mono φ x
  exact (CategoryTheory.mono_iff_injective _).1 this

theorem OMA.solution : type_of% @OMA.S_mo_38499.main := OMA.W229.aux
