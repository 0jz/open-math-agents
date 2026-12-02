import OMAStatements.S_mo_403687
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403687.main := by
  intro K V _ _ _ _ x y hx hy
  let f : (K ∙ x) ≃ₗ[K] (K ∙ y) :=
    (LinearEquiv.toSpanNonzeroSingleton K V x hx).symm ≪≫ₗ
      LinearEquiv.toSpanNonzeroSingleton K V y hy
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, ?_⟩
  have h1 := hg ⟨x, Submodule.mem_span_singleton_self x⟩
  rw [← h1]
  have h2 : (LinearEquiv.toSpanNonzeroSingleton K V x hx) 1 = ⟨x, Submodule.mem_span_singleton_self x⟩ := by
    ext; simp
  simp only [f, LinearEquiv.trans_apply, ← h2, LinearEquiv.symm_apply_apply]
  simp
