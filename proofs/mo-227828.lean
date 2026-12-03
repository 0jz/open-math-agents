import OMAStatements.S_mo_227828
import Mathlib

open MeasureTheory
open scoped MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_227828.main := by
  intro μ ν hν s hs hμ
  exact ⟨sᶜ, hs.measurableSet.compl, hμ, by simpa using hs.measure_zero ν⟩
