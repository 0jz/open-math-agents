import OMAStatements.S_mo_384084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384084.main := by
  intro d ι F s hs hconv hint
  apply Convex.helly_theorem (𝕜 := ℝ)
  · rw [finrank_euclideanSpace_fin]; exact hs
  · exact hconv
  · intro I hI hc
    rw [finrank_euclideanSpace_fin] at hc
    exact hint I hI hc
