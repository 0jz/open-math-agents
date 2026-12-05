import OMAStatements.S_mo_201838
import Mathlib

def OMA.ca : Quiver.Path OMA.S_mo_201838.Vertex.C OMA.S_mo_201838.Vertex.A :=
  Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inl rfl⟩⟩

def OMA.cb : Quiver.Path OMA.S_mo_201838.Vertex.C OMA.S_mo_201838.Vertex.B :=
  Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inr rfl⟩⟩

theorem OMA.no_path_aux (p : Quiver.Path OMA.S_mo_201838.Vertex.C OMA.S_mo_201838.Vertex.P) :
    False := by
  cases p with
  | cons q e =>
    obtain ⟨h⟩ := e
    rcases h with ⟨-, h | h⟩ | ⟨-, h⟩ <;> cases h

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_201838.main := by
  intro r ⟨hl⟩
  have f : (CategoryTheory.Quotient.functor r).obj OMA.S_mo_201838.Vertex.C ⟶
      (CategoryTheory.Quotient.functor r).obj OMA.S_mo_201838.Vertex.P :=
    hl.lift (BinaryFan.mk ((CategoryTheory.Quotient.functor r).map OMA.ca)
      ((CategoryTheory.Quotient.functor r).map OMA.cb))
  obtain ⟨p, -⟩ := (CategoryTheory.Quotient.functor r).map_surjective f
  exact OMA.no_path_aux p
