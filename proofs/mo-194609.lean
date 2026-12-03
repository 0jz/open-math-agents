import OMAStatements.S_mo_194609
import Mathlib

namespace OMA.W273

universe u

def BObj : Type (u + 1) := ULift.{u + 1} (Fin 3)

def BHom (x y : BObj.{u}) : Type u := ULift.{u} (PLift (x.down = y.down ∨ y.down = 0))

instance : CategoryTheory.Category.{u} BObj.{u} where
  Hom := BHom
  id x := ⟨⟨Or.inl rfl⟩⟩
  comp f g := ⟨⟨by
    obtain ⟨⟨f⟩⟩ := f
    obtain ⟨⟨g⟩⟩ := g
    rcases g with g | g
    · rcases f with f | f
      · exact Or.inl (f.trans g)
      · exact Or.inr (g ▸ f)
    · exact Or.inr g⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def XObj : Type (u + 1) := PUnit.{u + 2}

instance : CategoryTheory.Category.{u} XObj.{u} where
  Hom _ _ := PUnit.{u + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def VF : CategoryTheory.Functor BObj.{u} XObj.{u} where
  obj _ := PUnit.unit
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

instance : VF.{u}.Faithful where
  map_injective := by
    intro x y f g _
    obtain ⟨⟨f⟩⟩ := f
    obtain ⟨⟨g⟩⟩ := g
    rfl

def PP : CategoryTheory.ObjectProperty BObj.{u} := fun x => x.down = 0

theorem aux : ¬ (type_of% @OMA.S_mo_194609.main.{u}) := by
  intro h
  have hd := h BObj.{u} XObj.{u} VF.{u} PP.{u} ?_
  · obtain ⟨ι, a, f, hP, hfin⟩ := hd ⟨1⟩
    obtain ⟨hh, -⟩ := hfin ⟨2⟩ PUnit.unit (by
      intro i
      exfalso
      have h1 : (a i).down = 0 := hP i
      obtain ⟨⟨fi⟩⟩ := f i
      rw [h1] at fi
      revert fi
      decide)
    obtain ⟨⟨hh⟩⟩ := hh
    revert hh
    decide
  · intro b
    refine ⟨⟨0⟩, ⟨⟨Or.inr rfl⟩⟩, ⟨rfl, ?_⟩, ⟨rfl, rfl⟩⟩
    intro a' ha' f
    refine ⟨⟨⟨Or.inl (Eq.symm ha')⟩⟩, rfl, ?_⟩
    intro y _
    rfl

end OMA.W273

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194609.main) := OMA.W273.aux
