import OMAStatements.S_mo_325004

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_325004.main := by
  intro k _ X Y Z sY sZ _ _ _ _ _ _ _ _ _ g hg f _ _ _ hfin
  have := hfin
  have : IsSeparated (g ≫ sZ) := by rw [hg]; infer_instance
  have : IsSeparated g := IsSeparated.of_comp g sZ
  have : UniversallyClosed f := UniversallyClosed.of_comp_of_isSeparated f g
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨inferInstance, ⟨?_⟩⟩
  have hcl : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  have hop : IsOpen (Set.range f) := IsOpenImmersion.isOpen_range f
  have hne : (Set.range f).Nonempty := Set.range_nonempty _
  rcases isClopen_iff.mp ⟨hcl, hop⟩ with h | h
  · exact absurd h hne.ne_empty
  · exact Set.range_eq_univ.mp h
