import OMAStatements.S_mo_202553
import Mathlib

open OMA.S_mo_202553

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202553.main) := by
  intro h
  have h1 := h ℚ ℚ Empty (⊥ : Ideal ℚ) (fun i => i.elim) (fun i => i.elim)
  have h2 : (1 : ℚ) ∈ closureIdeal (⊥ : Ideal ℚ) (⨆ i : Empty, (i.elim : Ideal ℚ)) := by
    show ∀ s ∈ (⊥ : Ideal ℚ), ∃ n : ℕ, s ^ n * (1 : ℚ) ∈ (⨆ i : Empty, (i.elim : Ideal ℚ))
    intro s hs
    rw [Ideal.mem_bot] at hs
    exact ⟨1, by rw [hs]; simp⟩
  rw [h1, iSup_of_empty, Ideal.mem_bot] at h2
  exact one_ne_zero h2
