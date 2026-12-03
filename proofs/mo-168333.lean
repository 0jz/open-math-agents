import OMAStatements.S_mo_168333
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_168333.main := by
  intro G H _ _ _ _ _ _ _ _ _ _
  refine ⟨(TensorProduct.lift.equiv (RingHom.id ℤ) (OMA.S_mo_168333.Characters G)
    (OMA.S_mo_168333.Characters H) (AddCircle (1 : ℝ))).symm.toAddEquiv, ?_⟩
  intro f g h
  rfl
