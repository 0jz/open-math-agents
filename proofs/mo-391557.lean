import OMAStatements.S_mo_391557
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_391557.main := by
  intro C _ _ _ X hX Y Z ⟨φ⟩
  -- the (X, X) entry of φ.hom ≫ φ.inv = 𝟙
  have h1 : (biprod.inl ≫ φ.hom ≫ biprod.fst) ≫ (biprod.inl ≫ φ.inv ≫ biprod.fst)
      + (biprod.inl ≫ φ.hom ≫ biprod.snd) ≫ (biprod.inr ≫ φ.inv ≫ biprod.fst) = 𝟙 X := by
    calc (biprod.inl ≫ φ.hom ≫ biprod.fst) ≫ (biprod.inl ≫ φ.inv ≫ biprod.fst)
          + (biprod.inl ≫ φ.hom ≫ biprod.snd) ≫ (biprod.inr ≫ φ.inv ≫ biprod.fst)
        = biprod.inl ≫ φ.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr)
            ≫ φ.inv ≫ biprod.fst := by
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
      _ = 𝟙 X := by
          rw [biprod.total]; simp
  obtain ⟨q, hq⟩ := hX _ _ _ h1
  -- the (X, X) entry of φ composed with a unipotent automorphism of X ⊞ Z
  have h2 : biprod.inl ≫ (φ ≪≫ Biprod.unipotentLower
        (biprod.inr ≫ φ.inv ≫ biprod.fst ≫ q)).hom ≫ biprod.fst
      = (biprod.inl ≫ φ.hom ≫ biprod.fst)
        + ((biprod.inl ≫ φ.hom ≫ biprod.snd) ≫ (biprod.inr ≫ φ.inv ≫ biprod.fst)) ≫ q := by
    simp [Biprod.unipotentLower, Preadditive.comp_add]
  have : IsIso (biprod.inl ≫ (φ ≪≫ Biprod.unipotentLower
        (biprod.inr ≫ φ.inv ≫ biprod.fst ≫ q)).hom ≫ biprod.fst) := by
    rw [h2]; exact hq
  exact ⟨Biprod.isoElim (φ ≪≫ Biprod.unipotentLower (biprod.inr ≫ φ.inv ≫ biprod.fst ≫ q))⟩
