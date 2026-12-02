import OMAStatements.S_mo_468572

open WeakDual

theorem OMA.solution : type_of% @OMA.S_mo_468572.main := by
  intro A _ _ _
  have key : ∀ φ ψ : characterSpace ℂ A, RingHom.ker φ = RingHom.ker ψ → φ = ψ := by
    intro φ ψ h
    ext x
    have hx : x - algebraMap ℂ A (φ x) ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker]
      simp [map_sub, AlgHomClass.commutes]
    rw [h, RingHom.mem_ker] at hx
    simp only [map_sub, AlgHomClass.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_eq_zero] at hx
    exact hx.symm
  refine ⟨fun x z => ?_, fun I => ?_⟩
  · rw [CharacterSpace.mem_spectrum_iff_exists]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨CharacterSpace.equivAlgHom f, rfl⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨CharacterSpace.equivAlgHom.symm φ, rfl⟩
  · constructor
    · intro hI
      have hle : I ≤ RingHom.ker I.toCharacterSpace := fun a ha => by
        rw [RingHom.mem_ker]
        exact I.toCharacterSpace_apply_eq_zero_of_mem ha
      have heq : I = RingHom.ker I.toCharacterSpace :=
        hI.eq_of_le (WeakDual.ker_isMaximal _).ne_top hle
      refine ⟨I.toCharacterSpace, heq.symm, fun ψ hψ => key _ _ ?_⟩
      rw [hψ, ← heq]
    · rintro ⟨φ, hφ, -⟩
      rw [← hφ]
      exact WeakDual.ker_isMaximal φ
