import OMAStatements.S_mo_353651
import Mathlib

open AlgebraicGeometry CategoryTheory in
theorem OMA.W207.aux353651.{u} : ¬ (type_of% @OMA.S_mo_353651.main.{u}) := by
  intro h
  obtain ⟨U, hp, hq, f, hf⟩ := @h (ULift.{u} ℚ) inferInstance (Spec (.of (ULift.{u} ℚ))) (𝟙 _)
    inferInstance inferInstance inferInstance inferInstance (𝟙 _) (𝟙 _)
    (Category.id_comp _) (Category.id_comp _)
  exact hf rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353651.main) := OMA.W207.aux353651
