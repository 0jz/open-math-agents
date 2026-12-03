import OMAStatements.S_arxiv_2407_19999

namespace OMA.P_arxiv_2407_19999

open OMA.S_arxiv_2407_19999

theorem solution : type_of% @OMA.S_arxiv_2407_19999.main := by
  intro R M N _ _ _ _ _ _ _ _ _
  ext r
  simp only [Set.mem_inter_iff, stableAnnihilator, Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, a, b, hab⟩
    refine ⟨⟨n, a.comp (LinearMap.inl R M N), (LinearMap.fst R M N).comp b, fun x => ?_⟩,
      ⟨n, a.comp (LinearMap.inr R M N), (LinearMap.snd R M N).comp b, fun y => ?_⟩⟩
    · simpa using congr_arg Prod.fst (hab (x, 0))
    · simpa using congr_arg Prod.snd (hab (0, y))
  · rintro ⟨⟨n₁, a₁, b₁, h₁⟩, ⟨n₂, a₂, b₂, h₂⟩⟩
    let a : M × N →ₗ[R] (Fin (n₁ + n₂) → R) :=
      { toFun := fun p => Fin.addCases (a₁ p.1) (a₂ p.2)
        map_add' := fun p q => by
          ext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp
          · simp
        map_smul' := fun c p => by
          ext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp
          · simp }
    let b : (Fin (n₁ + n₂) → R) →ₗ[R] M × N :=
      { toFun := fun v =>
          (b₁ (fun i => v (Fin.castAdd n₂ i)), b₂ (fun j => v (Fin.natAdd n₁ j)))
        map_add' := fun u v => Prod.ext (b₁.map_add _ _) (b₂.map_add _ _)
        map_smul' := fun c v => Prod.ext (b₁.map_smul c _) (b₂.map_smul c _) }
    refine ⟨n₁ + n₂, a, b, fun ⟨x, y⟩ => ?_⟩
    ext
    · change b₁ (fun i => Fin.addCases (a₁ x) (a₂ y) (Fin.castAdd n₂ i)) = r • x
      simp only [Fin.addCases_left]
      exact h₁ x
    · change b₂ (fun j => Fin.addCases (a₁ x) (a₂ y) (Fin.natAdd n₁ j)) = r • y
      simp only [Fin.addCases_right]
      exact h₂ y


end OMA.P_arxiv_2407_19999

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_19999.main :=
  OMA.P_arxiv_2407_19999.solution
