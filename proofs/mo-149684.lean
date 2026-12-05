import OMAStatements.S_mo_149684

open Set Matroid

namespace OMA.S_mo_149684

lemma circuit_spanning_of_delete_base {α : Type*} {M : Matroid α} {C : Set α}
    (hne : C.Nonempty) (hCE : C ⊆ M.E)
    (hb : ∀ e ∈ C, M.IsBase (C \ {e})) : M.IsCircuit C ∧ M.Spanning C := by
  obtain ⟨e, he⟩ := hne
  refine ⟨?_, (hb e he).spanning_of_superset Set.sdiff_subset hCE⟩
  apply Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr
  refine ⟨?_, fun f hf => (hb f hf).indep⟩
  apply M.dep_of_not_indep _ hCE
  intro hI
  have heq := (hb e he).eq_of_subset_indep hI Set.sdiff_subset
  have he' : e ∈ C \ {e} := heq.symm ▸ he
  exact he'.2 (Set.mem_singleton e)

lemma compl_delete_eq {α : Type*} {E C : Set α} {e : α} (hCE : C ⊆ E) (he : e ∈ C) :
    E \ (C \ {e}) = insert e (E \ C) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
  by_cases hx : x = e
  · subst x
    simp [hCE he]
  · simp [hx]

end OMA.S_mo_149684

open OMA.S_mo_149684

theorem OMA.solution : type_of% @OMA.S_mo_149684.main := by
  intro α M
  constructor
  · rintro ⟨C, hC, hs, hdC, hds⟩
    refine ⟨C, hC.nonempty, hC.subset_ground, fun e he => ⟨?_, ?_⟩⟩
    · exact (hC.sdiff_singleton_isBasis he).isBase_of_spanning hs
    · rw [← compl_delete_eq hC.subset_ground he]
      exact ((hdC.sdiff_singleton_isBasis he).isBase_of_spanning hds).compl_isBase_of_dual
  · rintro ⟨C, hne, hCE, h⟩
    have hdual : ∀ e ∈ C, M.dual.IsBase (C \ {e}) := by
      intro e he
      apply (Matroid.dual_isBase_iff (Set.sdiff_subset.trans hCE)).mpr
      rw [compl_delete_eq hCE he]
      exact (h e he).2
    obtain ⟨hc, hs⟩ := circuit_spanning_of_delete_base hne hCE (fun e he => (h e he).1)
    obtain ⟨hdc, hds⟩ := circuit_spanning_of_delete_base hne
      (by simpa only [Matroid.dual_ground] using hCE) hdual
    exact ⟨C, hc, hs, hdc, hds⟩
