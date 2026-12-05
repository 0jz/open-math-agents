import OMAStatements.S_mo_431352
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431352.main := by
  intro R G M _ _ _ _ _ _ ρ _ B hB hBli
  constructor
  · rintro ⟨A, hBA, hAst, hAli, hAsp⟩
    have hdj : Disjoint B (A \ B) := Set.disjoint_sdiff_right
    have hun : B ∪ (A \ B) = A := Set.union_diff_cancel hBA
    rw [← hun] at hAli hAsp
    have h3 := (linearIndepOn_id_union_iff hdj).1 hAli
    refine ⟨Submodule.span R (A \ B), A \ B, ⟨h3.2.2, ?_⟩, ?_, h3.2.1, rfl⟩
    · rw [codisjoint_iff, ← Submodule.span_union, hAsp]
    · intro g x hx
      refine ⟨hAst g x hx.1, fun h => hx.2 ?_⟩
      have h1 := hB g⁻¹ _ h
      rwa [Representation.inv_self_apply] at h1
  · rintro ⟨N, C, hcompl, hCst, hCli, hCsp⟩
    refine ⟨B ∪ C, Set.subset_union_left, ?_, ?_, ?_⟩
    · rintro g x (hx | hx)
      · exact Or.inl (hB g x hx)
      · exact Or.inr (hCst g x hx)
    · exact hBli.id_union hCli (by rw [hCsp]; exact hcompl.disjoint)
    · rw [Submodule.span_union, hCsp]; exact hcompl.sup_eq_top
