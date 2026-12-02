import OMAStatements.S_mo_92751

theorem OMA.solution : type_of% @OMA.S_mo_92751.main := by
  intro K _ _ n k P hP
  let G := (Fin n → K) ≃ₗ[K] (Fin n → K)
  have horb : ∀ Q : Submodule K (Fin n → K), Module.finrank K Q = k → Q ∈ MulAction.orbit G P := by
    intro Q hQ
    let f : P ≃ₗ[K] Q := LinearEquiv.ofFinrankEq P Q (hP.trans hQ.symm)
    obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
    refine ⟨g, ?_⟩
    ext y
    change y ∈ P.map g.toLinearMap ↔ y ∈ Q
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := hg ⟨x, hx⟩
      rw [← this]
      exact (f ⟨x, hx⟩).2
    · intro hy
      refine ⟨(f.symm ⟨y, hy⟩ : Fin n → K), (f.symm ⟨y, hy⟩).2, ?_⟩
      have := hg (f.symm ⟨y, hy⟩)
      rw [← this]
      simp
  have hfin : ∀ Q ∈ MulAction.orbit G P, Module.finrank K Q = k := by
    rintro Q ⟨g, rfl⟩
    change Module.finrank K (P.map g.toLinearMap) = k
    rw [g.finrank_map_eq, hP]
  let e1 : {Q : Submodule K (Fin n → K) // Module.finrank K Q = k} ≃ MulAction.orbit G P :=
    { toFun := fun Q => ⟨Q.1, horb Q.1 Q.2⟩
      invFun := fun Q => ⟨Q.1, hfin Q.1 Q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e1.trans (MulAction.orbitEquivQuotientStabilizer G P)⟩
