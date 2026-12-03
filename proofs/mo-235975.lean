import OMAStatements.S_mo_235975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235975.main := by
  intro a b
  constructor
  · constructor
    · rintro ⟨ha, hb, hab⟩
      refine ⟨ha, ?_, ?_⟩
      · exact div_ne_zero hb ha
      · intro h
        apply hab
        grind
    · rintro ⟨ha, hratio0, hratio1⟩
      refine ⟨ha, ?_, ?_⟩
      · intro hb
        apply hratio0
        rw [hb]
        simp
      · intro hab
        apply hratio1
        rw [hab]
        simp
        grind
  · intro ha
    field_simp
