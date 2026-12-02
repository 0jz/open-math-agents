import OMAStatements.S_mo_347833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347833.main := by
  intro ε hε hε1 φ₁ φ₂ K hsum h1 h2 hL
  have ha : (-ε) ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hb : ε ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith, by linarith⟩
  have e1 : φ₁ (-ε) = 1 := by
    have := hsum _ ha
    have := h2 _ ha le_rfl
    linarith
  have e2 : φ₁ ε = 0 := h1 _ hb le_rfl
  have key := hL.dist_le_mul _ ha _ hb
  rw [e1, e2, Real.dist_eq, Real.dist_eq] at key
  have h3 : |(-ε) - ε| = 2*ε := by
    rw [abs_of_nonpos (by linarith)]; ring
  rw [h3] at key
  norm_num at key
  rw [div_le_iff₀ (by positivity)]
  linarith
