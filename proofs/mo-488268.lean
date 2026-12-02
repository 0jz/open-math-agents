import OMAStatements.S_mo_488268
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488268.main :=
  fun _ _ _ h => ⟨InnerProductSpace.ofNorm (𝕜 := ℝ) h⟩
