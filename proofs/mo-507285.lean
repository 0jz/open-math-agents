import OMAStatements.S_mo_507285

open CategoryTheory Opposite

private def addYoneda (C : Type) [SmallCategory C] [Preadditive C] :
    C ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj X :=
    { obj := fun Y => AddCommGrpCat.of (Y.unop ⟶ X)
      map := fun {Y Z} f => AddCommGrpCat.ofHom
        { toFun := fun g => f.unop ≫ g
          map_zero' := by simp
          map_add' := fun _ _ => by simp }
      map_id := fun _ => by ext; simp
      map_comp := fun _ _ => by ext; simp }
  map {X Y} f :=
    { app := fun Z => AddCommGrpCat.ofHom
        { toFun := fun g => g ≫ f
          map_zero' := by simp
          map_add' := fun _ _ => by simp }
      naturality := fun _ _ _ => by ext; simp }
  map_id := fun _ => by ext; simp
  map_comp := fun _ _ => by ext; simp

theorem OMA.solution : type_of% @OMA.S_mo_507285.main := by
  intro C _ _
  refine ⟨addYoneda C, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun {X Y} η => ⟨η.app (op X) (𝟙 X), ?_⟩⟩
    ext Z (g : Z.unop ⟶ X)
    have hnat := ConcreteCategory.congr_hom (η.naturality (g.op : op X ⟶ Z)) (𝟙 X)
    change η.app Z (g ≫ 𝟙 X) = g ≫ η.app (op X) (𝟙 X) at hnat
    rw [Category.comp_id] at hnat
    exact hnat.symm
  · refine ⟨fun {X Y} f g h => ?_⟩
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app h (op X)) (𝟙 X)
    change 𝟙 X ≫ f = 𝟙 X ≫ g at h1
    simpa using h1
  · intro X
    refine ⟨fun {Y Z} f g => ?_⟩
    ext (h : Y.unop ⟶ X)
    change (f + g).unop ≫ h = f.unop ≫ h + g.unop ≫ h
    simp
  · intro X F G _ _ e he h
    obtain ⟨x₀, hx₀⟩ := he (op X) (h.app (op X) (𝟙 X))
    refine ⟨{
      app := fun Y => AddCommGrpCat.ofHom
        { toFun := fun (u : Y.unop ⟶ X) => F.map (u.op : op X ⟶ Y) x₀
          map_zero' := by
            change F.map (0 : op X ⟶ Y) x₀ = 0
            simp
          map_add' := fun (u v : Y.unop ⟶ X) => by
            change F.map ((u.op : op X ⟶ Y) + (v.op : op X ⟶ Y)) x₀ =
              F.map (u.op : op X ⟶ Y) x₀ + F.map (v.op : op X ⟶ Y) x₀
            rw [Functor.map_add]
            rfl }
      naturality := fun Y Z u => by
        ext (v : Y.unop ⟶ X)
        change F.map ((v.op : op X ⟶ Y) ≫ u) x₀ = F.map u (F.map (v.op : op X ⟶ Y) x₀)
        rw [Functor.map_comp]
        rfl
    }, ?_⟩
    ext Y (u : Y.unop ⟶ X)
    change e.app Y (F.map (u.op : op X ⟶ Y) x₀) = h.app Y u
    have hnat1 := ConcreteCategory.congr_hom (e.naturality (u.op : op X ⟶ Y)) x₀
    have hnat2 := ConcreteCategory.congr_hom (h.naturality (u.op : op X ⟶ Y)) (𝟙 X)
    change e.app Y (F.map (u.op : op X ⟶ Y) x₀) = G.map (u.op : op X ⟶ Y) (e.app (op X) x₀) at hnat1
    change h.app Y (u ≫ 𝟙 X) = G.map (u.op : op X ⟶ Y) (h.app (op X) (𝟙 X)) at hnat2
    rw [Category.comp_id] at hnat2
    calc e.app Y (F.map (u.op : op X ⟶ Y) x₀)
        = G.map (u.op : op X ⟶ Y) (e.app (op X) x₀) := hnat1
      _ = G.map (u.op : op X ⟶ Y) (h.app (op X) (𝟙 X)) := by rw [hx₀]
      _ = h.app Y u := hnat2.symm
