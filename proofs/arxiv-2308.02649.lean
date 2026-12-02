import OMAStatements.S_arxiv_2308_02649
import Mathlib

open OMA.S_arxiv_2308_02649

private lemma allPairs {n : ℕ} {f : Fin (2*n) → ℤ} {w : ℤ}
    (h : ∀ j : Fin (2*n), j.val < n → f j + f j.rev = w) (j : Fin (2*n)) : f j + f j.rev = w := by
  by_cases hj : j.val < n
  · exact h j hj
  · have hr : j.rev.val < n := by rw [Fin.val_rev]; omega
    simpa [add_comm] using h j.rev hr

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02649.main := by
  intro n σ h i hi
  let f : Fin (2*n) → ℤ := fun j => j.val
  have hf : f ∈ X0 n := by
    refine ⟨(2*n : ℕ) - (1 : ℤ), ?_⟩
    intro j _
    simp only [f, Fin.val_rev]
    have := j.isLt
    omega
  obtain ⟨w, hw⟩ := h f hf
  have H (j : Fin (2*n)) := allPairs hw j
  change ∀ j : Fin (2*n), (σ j).val + ((σ j.rev).val : ℤ) = w at H
  let z : Fin (2*n) := ⟨0, by omega⟩
  have A := H (σ.symm z)
  have B := H (σ.symm z.rev)
  simp only [Equiv.apply_symm_apply, Fin.val_rev, z] at A B
  have C := H i
  have D := (σ (σ.symm z).rev).isLt
  omega
