import OMAStatements.S_mo_372513
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372513.main := by
  intro ε l hε
  exact ⟨SzemerediRegularity.bound ε l, fun α _ _ G _ hl => szemeredi_regularity G hε hl⟩
