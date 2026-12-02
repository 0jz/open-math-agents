import OMAStatements.S_mo_514910
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_514910.main := by
  intro R M _ _ _ _ _ _ _ _ h
  rw [isSimpleModule_iff]
  haveI : Nontrivial (Submodule R M) := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
  refine { eq_bot_or_eq_top := fun N => ?_ }
  obtain ⟨N', hN⟩ := exists_isCompl N
  obtain ⟨c, hc⟩ := h (N.projection N' hN)
  by_cases h0 : c = 0
  · left
    rw [eq_bot_iff]
    intro x hx
    have h1 := hc x
    rw [Submodule.projection_apply_of_mem_left hN hx, h0, zero_smul] at h1
    exact (Submodule.mem_bot R).2 h1
  · right
    rw [eq_top_iff]
    intro x _
    have hmem := Submodule.projection_apply_mem hN x
    rw [hc x] at hmem
    have h2 := N.smul_mem (algebraMap ℂ R c⁻¹) hmem
    rwa [algebraMap_smul, inv_smul_smul₀ h0] at h2
