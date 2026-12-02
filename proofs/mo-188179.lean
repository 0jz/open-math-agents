import OMAStatements.S_mo_188179
import Mathlib

open CategoryTheory Category Functor in
theorem OMA.W258.aux.{u, v, u₁, u₂, u₃, v₁, v₂, v₃} {C : Type u} {D : Type u₁} {E : Type u₂} {H : Type u₃}
    [Category.{v} C] [Category.{v₁} D] [Category.{v₂} E] [Category.{v₃} H]
    {G : C ⥤ D} {F : D ⥤ C} {G' : C ⥤ E} {F' : E ⥤ C}
    {G'' : C ⥤ H} {F'' : H ⥤ C}
    (a : G ⊣ F) (b : G' ⊣ F') (c : G'' ⊣ F'') :
    (∀ (U : D ⥤ E) (T : F ⟶ U ⋙ F'), ∃! S : G' ⟶ G ⋙ U,
      OMA.S_mo_188179.IsMate a b T S ∧ ∀ X : C, S.app X =
        G'.map (a.unit.app X ≫ T.app (G.obj X)) ≫ b.counit.app (U.obj (G.obj X))) ∧
    OMA.S_mo_188179.IsMate a a (U := 𝟭 D) (𝟙 F) (𝟙 G) ∧
    (∀ {U : D ⥤ E} {V : E ⥤ H}
      {T : F ⟶ U ⋙ F'} {T' : F' ⟶ V ⋙ F''}
      {S : G' ⟶ G ⋙ U} {S' : G'' ⟶ G' ⋙ V},
      OMA.S_mo_188179.IsMate a b T S → OMA.S_mo_188179.IsMate b c T' S' →
      OMA.S_mo_188179.IsMate a c (U := U ⋙ V) (T ≫ whiskerLeft U T') (S' ≫ whiskerRight S V)) ∧
    (∀ {U V : D ⥤ E} (θ : U ⟶ V) {T : F ⟶ U ⋙ F'} {S : G' ⟶ G ⋙ U},
      OMA.S_mo_188179.IsMate a b T S →
      OMA.S_mo_188179.IsMate a b (T ≫ whiskerRight θ F') (S ≫ whiskerLeft G θ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U T
    have hnat : ∀ {X Y : C} (f : X ⟶ Y),
        G'.map f ≫ (G'.map (a.unit.app Y ≫ T.app (G.obj Y)) ≫ b.counit.app (U.obj (G.obj Y))) =
        (G'.map (a.unit.app X ≫ T.app (G.obj X)) ≫ b.counit.app (U.obj (G.obj X))) ≫
          U.map (G.map f) := by
      intro X Y f
      have h1 := b.counit.naturality (U.map (G.map f))
      have h2 := T.naturality (G.map f)
      have h3 := a.unit.naturality f
      simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h1 h2 h3
      rw [assoc, ← h1, ← assoc, ← assoc, ← G'.map_comp, ← G'.map_comp]
      have hAB : f ≫ a.unit.app Y ≫ T.app (G.obj Y) =
          (a.unit.app X ≫ T.app (G.obj X)) ≫ F'.map (U.map (G.map f)) := by
        rw [← assoc, h3, assoc, h2, assoc]
      rw [hAB]
    refine ⟨{ app := fun X => G'.map (a.unit.app X ≫ T.app (G.obj X)) ≫
                b.counit.app (U.obj (G.obj X)),
              naturality := fun X Y f => hnat f }, ⟨?_, fun X => rfl⟩, ?_⟩
    · intro X
      have h1 := b.unit.naturality (a.unit.app X ≫ T.app (G.obj X))
      have h2 := b.right_triangle_components (U.obj (G.obj X))
      simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h1 h2
      show b.unit.app X ≫ F'.map (G'.map (a.unit.app X ≫ T.app (G.obj X)) ≫
        b.counit.app (U.obj (G.obj X))) = a.unit.app X ≫ T.app (G.obj X)
      rw [Functor.map_comp, ← assoc, ← h1, assoc, h2, comp_id]
    · intro S' hS'
      ext X
      exact hS'.2 X
  · intro X
    simp
  · intro U V T T' S S' h1 h2 X
    have e1 := h1 X
    have e2 := h2 X
    have e3 := T'.naturality (S.app X)
    simp only [Functor.comp_map, Functor.comp_obj] at e1 e2 e3
    simp only [NatTrans.comp_app, Functor.map_comp, Functor.comp_obj, whiskerRight_app,
      whiskerLeft_app]
    rw [← assoc, e2, assoc, ← e3, ← assoc, e1, assoc]
  · intro U V θ T S h1 X
    have e1 := h1 X
    simp only [NatTrans.comp_app, Functor.map_comp, Functor.comp_obj, whiskerRight_app,
      whiskerLeft_app]
    rw [← assoc, e1, assoc]

theorem OMA.solution : type_of% @OMA.S_mo_188179.main := OMA.W258.aux
