import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

namespace OMA.S_mo_207014

open CategoryTheory

structure EndCat : Type 1 where
  cat : Cat.{0, 0}
  endo : cat ⟶ cat

structure EndCatHom (X Y : EndCat) : Type where
  hom : X.cat ⟶ Y.cat
  comm : X.endo ≫ hom = hom ≫ Y.endo

instance : Category EndCat where
  Hom := EndCatHom
  id X := ⟨𝟙 X.cat, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [← Category.assoc, f.comm, Category.assoc, g.comm, ← Category.assoc]⟩
  id_comp f := by cases f; dsimp; simp
  comp_id f := by cases f; dsimp; simp
  assoc f g h := by cases f; cases g; cases h; dsimp; simp only [Category.assoc]

def HasFrobeniusAdj (X : EndCat) : Prop :=
  ∃ F : X.cat ⥤ X.cat, Nonempty (F ⊣ X.endo.toFunctor) ∧ Nonempty (X.endo.toFunctor ⊣ F)

def HasBothAdjoints (X : EndCat) : Prop :=
  (∃ F : X.cat ⥤ X.cat, Nonempty (F ⊣ X.endo.toFunctor)) ∧
  (∃ G : X.cat ⥤ X.cat, Nonempty (X.endo.toFunctor ⊣ G))

def CatF : ObjectProperty EndCat := HasFrobeniusAdj

def CatF2 : ObjectProperty EndCat := HasBothAdjoints

theorem main :
    Nonempty (Reflective CatF.ι) ∧ Nonempty (Reflective CatF2.ι) := by
  sorry

end OMA.S_mo_207014
