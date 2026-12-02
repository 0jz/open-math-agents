import OMAStatements.S_mo_384084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384084.main := by
  intro d ι F s h1 h2 h3
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  apply Convex.helly_theorem (𝕜 := ℝ) (by rw [hd]; exact h1) h2
  intro I hI hc
  exact h3 I hI (by rw [hc, hd])
