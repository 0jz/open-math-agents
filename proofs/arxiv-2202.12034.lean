import OMAStatements.S_arxiv_2202_12034

open OMA.S_arxiv_2202_12034

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_12034.main := by
  intro n A _hA x
  dsimp only
  set Δ := LatticeHull A
  constructor
  · rintro ⟨a, ha, b, hb, hab, hmin⟩
    let F : Set (Point n) := {c ∈ Δ | dotProduct c x = dotProduct a x}
    have haF : a ∈ F := ⟨ha, rfl⟩
    have hbF : b ∈ F := by
      refine ⟨hb, le_antisymm ?_ ?_⟩
      · exact (hmin a ha).2
      · exact (hmin b hb).1
    refine ⟨F, ?_, ?_, ?_⟩
    · intro _hne
      let lLin : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun c => -(dotProduct c x)
          map_add' := fun u v => by
            simp only [add_dotProduct, neg_add]
          map_smul' := fun r u => by
            simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply, mul_neg] }
      let l : StrongDual ℝ (Point n) := lLin.toContinuousLinearMap
      refine ⟨l, ?_⟩
      ext c
      simp only [F, Set.mem_setOf_eq, l, LinearMap.coe_toContinuousLinearMap', lLin,
        LinearMap.coe_mk, AddHom.coe_mk, neg_le_neg_iff]
      constructor
      · rintro ⟨hcΔ, hceq⟩
        refine ⟨hcΔ, fun d hd => ?_⟩
        rw [hceq]
        exact (hmin d hd).1
      · rintro ⟨hcΔ, hcle⟩
        refine ⟨hcΔ, le_antisymm ?_ ?_⟩
        · exact hcle a ha
        · exact (hmin c hcΔ).1
    · intro hsub
      exact hab (hsub haF hbF)
    · intro c hc d hd
      rw [hc.2]
      exact (hmin d hd).1
  · rintro ⟨F, hexp, hnot_sub, hcone⟩
    obtain ⟨a, haF, b, hbF, hab⟩ := Set.not_subsingleton_iff.mp hnot_sub
    have hsubΔ : F ⊆ Δ := hexp.subset
    exact ⟨a, hsubΔ haF, b, hsubΔ hbF, hab, fun c hc => ⟨hcone a haF c hc, hcone b hbF c hc⟩⟩
