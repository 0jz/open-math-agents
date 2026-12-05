import OMAStatements.S_mo_282974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282974.main := by
  intro c hc
  have h0 : OMA.S_mo_282974.Hilbert 0 := by
    refine ⟨0, ⊤, fun _ _ _ => Submodule.mem_top, 0, fun n _ => ?_⟩
    have hsub : Subsingleton (OMA.S_mo_282974.R 0 ⧸ (⊤ : Ideal (OMA.S_mo_282974.R 0))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [Module.finrank_zero_of_subsingleton]
    simp
  obtain ⟨z, hz0⟩ : ∃ z : OMA.S_mo_282974.G, (z : Polynomial ℚ) = 0 :=
    ⟨⟨0, Subsemigroup.subset_closure h0⟩, rfl⟩
  have hz : ∀ y : OMA.S_mo_282974.G, y * z = z := by
    intro y
    apply Subtype.ext
    rw [MulMemClass.coe_mul, hz0, mul_zero]
  refine ⟨fun x => c x z, fun x y => ?_⟩
  have h := hc x y z
  rw [hz y] at h
  linear_combination h
