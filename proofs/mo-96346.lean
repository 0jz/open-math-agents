import OMAStatements.S_mo_96346

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

private lemma preservesFiniteLimits_of_rightAdjoint
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    {l : D ⥤ C} {r : C ⥤ D} (adj : l ⊣ r) : PreservesFiniteLimits r :=
  @PreservesLimitsOfSize.preservesFiniteLimits.{v₁, u₁} _ _ _ _ r adj.rightAdjoint_preservesLimits

theorem OMA.solution : type_of% @OMA.S_mo_96346.main := by
  intro C D _ _ r l _ _ adj G _
  have : PreservesFiniteLimits r := preservesFiniteLimits_of_rightAdjoint adj
  have : PreservesFiniteLimits (r ⋙ G) := comp_preservesFiniteLimits r G
  refine ⟨?_, ?_⟩
  · intro h
    have : ∀ X : C, IsIso (adj.unit.app (G.obj (r.obj X))) := h
    let e : (r ⋙ G) ≅ ((r ⋙ G) ⋙ l) ⋙ r :=
      NatIso.ofComponents (fun X => asIso (adj.unit.app (G.obj (r.obj X))))
        (fun {X Y} f => adj.unit.naturality (G.map (r.map f)))
    have : PreservesFiniteLimits (((r ⋙ G) ⋙ l) ⋙ r) :=
      preservesFiniteLimits_of_natIso e
    exact preservesFiniteLimits_of_reflects_of_preserves ((r ⋙ G) ⋙ l) r
  · intro _
    exact comp_preservesFiniteLimits (r ⋙ G) l
