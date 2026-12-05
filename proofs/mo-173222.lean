import OMAStatements.S_mo_173222
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_173222.main := by
  intro C _ R S L F η _ _ adj
  have key : ∀ {A B : C} (s : A ⟶ B) (X : C),
      Function.Bijective (fun g : F.obj B ⟶ X => F.map s ≫ g) ↔
      Function.Bijective (fun g : B ⟶ L.obj X => s ≫ g) := by
    intro A B s X
    have h : (fun g : B ⟶ L.obj X => s ≫ g) =
        (adj.homEquiv A X) ∘ (fun g : F.obj B ⟶ X => F.map s ≫ g) ∘
          (adj.homEquiv B X).symm := by
      funext g
      simp [Adjunction.homEquiv_naturality_left]
    rw [h, Equiv.comp_bijective, Equiv.bijective_comp]
  constructor
  · intro h A B s hs X hX
    exact (key s X).2 (h X hX s hs)
  · intro h X hX A B s hs
    exact (key s X).1 (h s hs X hX)
