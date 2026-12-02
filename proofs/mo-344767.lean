import OMAStatements.S_mo_344767
import Mathlib

namespace OMA.W257

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

theorem prodIso {C : Type u} [Category.{v} C] {X Y P Q : C} (p1 : P ⟶ X) (p2 : P ⟶ Y)
    (hP : IsLimit (BinaryFan.mk p1 p2)) (E : Q ≅ P) (θ : X ≅ X) (φ : Y ≅ Y)
    (q1 : Q ⟶ X) (q2 : Q ⟶ Y) (h1 : q1 = E.hom ≫ p1 ≫ θ.hom) (h2 : q2 = E.hom ≫ p2 ≫ φ.hom) :
    Nonempty (IsLimit (BinaryFan.mk q1 q2)) := by
  subst h1 h2
  refine ⟨BinaryFan.IsLimit.mk _
    (fun f g => (BinaryFan.IsLimit.lift' hP (f ≫ θ.inv) (g ≫ φ.inv)).1 ≫ E.inv) ?_ ?_ ?_⟩
  · intro T f g
    have h : (BinaryFan.IsLimit.lift' hP (f ≫ θ.inv) (g ≫ φ.inv)).1 ≫ p1 = f ≫ θ.inv :=
      (BinaryFan.IsLimit.lift' hP (f ≫ θ.inv) (g ≫ φ.inv)).2.1
    show ((BinaryFan.IsLimit.lift' hP (f ≫ θ.inv) (g ≫ φ.inv)).1 ≫ E.inv) ≫
      (E.hom ≫ p1 ≫ θ.hom) = f
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, h, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  · intro T f g
    have h : (BinaryFan.IsLimit.lift' hP (f ≫ θ.inv) (g ≫ φ.inv)).1 ≫ p2 = g ≫ φ.inv :=
      (BinaryFan.IsLimit.lift' hP (f ≫ θ.inv) (g ≫ φ.inv)).2.2
    show ((BinaryFan.IsLimit.lift' hP (f ≫ θ.inv) (g ≫ φ.inv)).1 ≫ E.inv) ≫
      (E.hom ≫ p2 ≫ φ.hom) = g
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, h, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  · intro T f g l hl1 hl2
    have hl1' : l ≫ E.hom ≫ p1 ≫ θ.hom = f := hl1
    have hl2' : l ≫ E.hom ≫ p2 ≫ φ.hom = g := hl2
    have h1 : (BinaryFan.IsLimit.lift' hP (f ≫ θ.inv) (g ≫ φ.inv)).1 ≫ p1 = f ≫ θ.inv :=
      (BinaryFan.IsLimit.lift' hP (f ≫ θ.inv) (g ≫ φ.inv)).2.1
    have h2 : (BinaryFan.IsLimit.lift' hP (f ≫ θ.inv) (g ≫ φ.inv)).1 ≫ p2 = g ≫ φ.inv :=
      (BinaryFan.IsLimit.lift' hP (f ≫ θ.inv) (g ≫ φ.inv)).2.2
    have a1 : (l ≫ E.hom) ≫ p1 = (BinaryFan.IsLimit.lift' hP (f ≫ θ.inv) (g ≫ φ.inv)).1 ≫ p1 := by
      rw [h1, ← hl1']
      simp
    have a2 : (l ≫ E.hom) ≫ p2 = (BinaryFan.IsLimit.lift' hP (f ≫ θ.inv) (g ≫ φ.inv)).1 ≫ p2 := by
      rw [h2, ← hl2']
      simp
    have hh : l ≫ E.hom = (BinaryFan.IsLimit.lift' hP (f ≫ θ.inv) (g ≫ φ.inv)).1 :=
      BinaryFan.IsLimit.hom_ext hP a1 a2
    rw [← hh, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem part2 (C : Type u) [Category.{v} C] (m : CartesianMonoidalCategory C)
    (n : MonoidalCategory C)
    (hT : @tensor C _ m.toMonoidalCategory = @tensor C _ n)
    (hU : m.tensorUnit = n.tensorUnit) :
    ∃ k : CartesianMonoidalCategory C, k.toMonoidalCategory = n := by
  have e : ∀ X Y : C, m.tensorObj X Y = n.tensorObj X Y :=
    fun X Y => Functor.congr_obj hT (X, Y)
  have hwl : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'),
      n.whiskerLeft X g = eqToHom (e X Y).symm ≫ m.whiskerLeft X g ≫ eqToHom (e X Y') := by
    intro X Y Y' g
    have h := Functor.congr_hom hT (X := (X, Y)) (Y := (X, Y')) ((𝟙 X, g) : (X, Y) ⟶ (X, Y'))
    have h1 : (@tensor C _ m.toMonoidalCategory).map ((𝟙 X, g) : (X, Y) ⟶ (X, Y'))
        = m.whiskerLeft X g := @MonoidalCategory.id_tensorHom C _ m.toMonoidalCategory X _ _ g
    have h2 : (@tensor C _ n).map ((𝟙 X, g) : (X, Y) ⟶ (X, Y'))
        = n.whiskerLeft X g := @MonoidalCategory.id_tensorHom C _ n X _ _ g
    rw [h1, h2] at h
    rw [h]
    simp
  have hwr : ∀ {X X' : C} (f : X ⟶ X') (Y : C),
      n.whiskerRight f Y = eqToHom (e X Y).symm ≫ m.whiskerRight f Y ≫ eqToHom (e X' Y) := by
    intro X X' f Y
    have h := Functor.congr_hom hT (X := (X, Y)) (Y := (X', Y)) ((f, 𝟙 Y) : (X, Y) ⟶ (X', Y))
    have h1 : (@tensor C _ m.toMonoidalCategory).map ((f, 𝟙 Y) : (X, Y) ⟶ (X', Y))
        = m.whiskerRight f Y := @MonoidalCategory.tensorHom_id C _ m.toMonoidalCategory _ _ f Y
    have h2 : (@tensor C _ n).map ((f, 𝟙 Y) : (X, Y) ⟶ (X', Y))
        = n.whiskerRight f Y := @MonoidalCategory.tensorHom_id C _ n _ _ f Y
    rw [h1, h2] at h
    rw [h]
    simp
  let tn : IsTerminal n.tensorUnit := IsTerminal.ofIso m.isTerminalTensorUnit (eqToIso hU)
  have hfrom : ∀ Y : C, tn.from Y = m.isTerminalTensorUnit.from Y ≫ eqToHom hU :=
    fun Y => tn.hom_ext _ _
  have hr : ∀ X : C, m.tensorObj X m.tensorUnit = n.tensorObj X n.tensorUnit :=
    fun X => (e X _).trans (congrArg (n.tensorObj X) hU)
  have hl : ∀ Y : C, m.tensorObj m.tensorUnit Y = n.tensorObj n.tensorUnit Y :=
    fun Y => (e _ Y).trans (congrArg (fun Z => n.tensorObj Z Y) hU)
  have key : ∀ X Y : C, Nonempty (IsLimit (BinaryFan.mk
      (n.whiskerLeft X (tn.from Y) ≫ (n.rightUnitor X).hom)
      (n.whiskerRight (tn.from X) Y ≫ (n.leftUnitor Y).hom))) := by
    intro X Y
    refine prodIso (m.fst X Y) (m.snd X Y) (m.tensorProductIsBinaryProduct X Y)
      (eqToIso (e X Y).symm)
      ((m.rightUnitor X).symm ≪≫ eqToIso (hr X) ≪≫ n.rightUnitor X)
      ((m.leftUnitor Y).symm ≪≫ eqToIso (hl Y) ≪≫ n.leftUnitor Y) _ _ ?_ ?_
    · rw [m.fst_def, hwl, hfrom,
        @MonoidalCategory.whiskerLeft_comp C _ m.toMonoidalCategory,
        @MonoidalCategory.whiskerLeft_eqToHom C _ m.toMonoidalCategory]
      simp
    · rw [m.snd_def, hwr, hfrom,
        @MonoidalCategory.comp_whiskerRight C _ m.toMonoidalCategory,
        @MonoidalCategory.eqToHom_whiskerRight C _ m.toMonoidalCategory]
      simp
  exact ⟨{ toMonoidalCategory := n
           isTerminalTensorUnit := tn
           fst := fun X Y => n.whiskerLeft X (tn.from Y) ≫ (n.rightUnitor X).hom
           snd := fun X Y => n.whiskerRight (tn.from X) Y ≫ (n.leftUnitor Y).hom
           fst_def := fun _ _ => rfl
           snd_def := fun _ _ => rfl
           tensorProductIsBinaryProduct := fun X Y => (key X Y).some }, rfl⟩

abbrev AB := AddCommGrpCat.{0}

noncomputable def negIso (G : AB) : G ≅ G where
  hom := -𝟙 G
  inv := -𝟙 G
  hom_inv_id := by simp
  inv_hom_id := by simp

noncomputable def T0 : LimitCone (Functor.empty.{0} AB) :=
  ⟨_, (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit.{1})).isTerminal⟩

noncomputable def pr1 (G H : AB) : AddCommGrpCat.of (G × H) ⟶ G :=
  AddCommGrpCat.ofHom (AddMonoidHom.fst G H)

noncomputable def pr2 (G H : AB) : AddCommGrpCat.of (G × H) ⟶ H :=
  AddCommGrpCat.ofHom (AddMonoidHom.snd G H)

noncomputable def B1 (G H : AB) : LimitCone (pair G H) where
  cone := BinaryFan.mk (pr1 G H) (pr2 G H)
  isLimit := (AddCommGrpCat.binaryProductLimitCone G H).isLimit

noncomputable def B2 (G H : AB) : LimitCone (pair G H) where
  cone := BinaryFan.mk (𝟙 _ ≫ pr1 G H ≫ (negIso G).hom) (𝟙 _ ≫ pr2 G H ≫ (negIso H).hom)
  isLimit := (prodIso (pr1 G H) (pr2 G H) (B1 G H).isLimit (Iso.refl _) (negIso G) (negIso H)
    _ _ rfl rfl).some

noncomputable def M1 : CartesianMonoidalCategory AB :=
  CartesianMonoidalCategory.ofChosenFiniteProducts T0 B1

noncomputable def M2 : CartesianMonoidalCategory AB :=
  CartesianMonoidalCategory.ofChosenFiniteProducts T0 B2

theorem tw1 {P P' X Y : AB} (T : P ⟶ P') (p : P' ⟶ Y) (p' : P ⟶ X) (f : X ⟶ Y)
    (h : T ≫ p = p' ≫ f) :
    T ≫ (𝟙 _ ≫ p ≫ (negIso Y).hom) = (𝟙 _ ≫ p' ≫ (negIso X).hom) ≫ f := by
  simp only [negIso, Category.id_comp, Preadditive.comp_neg, Preadditive.neg_comp,
    Category.comp_id]
  rw [h]

theorem idc {A B : AB} (x y : A ⟶ B) (h : x = y) : x = 𝟙 _ ≫ y ≫ 𝟙 _ := by
  simp [h]

theorem tw3 {P Q R X : AB} (α α' : P ⟶ Q) (hα : α = α') (p : Q ⟶ X) (q : P ⟶ R) (r : R ⟶ X)
    (h1 : α ≫ p = q ≫ r)
    (h2 : α' ≫ (𝟙 _ ≫ p ≫ (negIso X).hom) =
      (𝟙 _ ≫ q ≫ (negIso R).hom) ≫ (𝟙 _ ≫ r ≫ (negIso X).hom)) :
    q ≫ r = 𝟙 _ ≫ (q ≫ r) ≫ (negIso X).hom := by
  subst hα
  simp only [negIso, Category.id_comp, Preadditive.comp_neg, Preadditive.neg_comp,
    Category.comp_id, neg_neg] at h2 ⊢
  rw [← h1, h2]
  exact h1

theorem thom_eq {X1 X2 Y1 Y2 : AB} (f : X1 ⟶ Y1) (g : X2 ⟶ Y2) :
    CartesianMonoidalCategory.ofChosenFiniteProducts.tensorHom B1 f g =
      CartesianMonoidalCategory.ofChosenFiniteProducts.tensorHom B2 f g := by
  have a1 : CartesianMonoidalCategory.ofChosenFiniteProducts.tensorHom B1 f g ≫ pr1 Y1 Y2
      = pr1 X1 X2 ≫ f :=
    (BinaryFan.IsLimit.lift' (B1 Y1 Y2).isLimit (pr1 X1 X2 ≫ f) (pr2 X1 X2 ≫ g)).2.1
  have a2 : CartesianMonoidalCategory.ofChosenFiniteProducts.tensorHom B1 f g ≫ pr2 Y1 Y2
      = pr2 X1 X2 ≫ g :=
    (BinaryFan.IsLimit.lift' (B1 Y1 Y2).isLimit (pr1 X1 X2 ≫ f) (pr2 X1 X2 ≫ g)).2.2
  have b1 : CartesianMonoidalCategory.ofChosenFiniteProducts.tensorHom B2 f g ≫
      (𝟙 _ ≫ pr1 Y1 Y2 ≫ (negIso Y1).hom) = (𝟙 _ ≫ pr1 X1 X2 ≫ (negIso X1).hom) ≫ f :=
    (BinaryFan.IsLimit.lift' (B2 Y1 Y2).isLimit ((𝟙 _ ≫ pr1 X1 X2 ≫ (negIso X1).hom) ≫ f)
      ((𝟙 _ ≫ pr2 X1 X2 ≫ (negIso X2).hom) ≫ g)).2.1
  have b2 : CartesianMonoidalCategory.ofChosenFiniteProducts.tensorHom B2 f g ≫
      (𝟙 _ ≫ pr2 Y1 Y2 ≫ (negIso Y2).hom) = (𝟙 _ ≫ pr2 X1 X2 ≫ (negIso X2).hom) ≫ g :=
    (BinaryFan.IsLimit.lift' (B2 Y1 Y2).isLimit ((𝟙 _ ≫ pr1 X1 X2 ≫ (negIso X1).hom) ≫ f)
      ((𝟙 _ ≫ pr2 X1 X2 ≫ (negIso X2).hom) ≫ g)).2.2
  have c1 := tw1 _ _ _ _ a1
  have c2 := tw1 _ _ _ _ a2
  exact BinaryFan.IsLimit.hom_ext (B2 Y1 Y2).isLimit (c1.trans b1.symm) (c2.trans b2.symm)

theorem sameT : @tensor AB _ M1.toMonoidalCategory = @tensor AB _ M2.toMonoidalCategory := by
  refine CategoryTheory.Functor.ext (fun X => rfl) ?_
  rintro ⟨X1, X2⟩ ⟨Y1, Y2⟩ ⟨f, g⟩
  exact idc _ _ (thom_eq f g)

theorem neq {A : AB} (f : A ⟶ AddCommGrpCat.of ℤ) (a : A) (ha : f.hom a = 1) :
    f ≠ 𝟙 _ ≫ f ≫ (negIso _).hom := by
  intro h
  have h2 : f = -f := by
    have h0 := h
    simp only [negIso, Category.id_comp, Preadditive.comp_neg, Category.comp_id] at h0
    exact h0
  have h3 := congrArg (fun g : A ⟶ AddCommGrpCat.of ℤ => g.hom a) h2
  simp only [AddCommGrpCat.hom_neg, AddMonoidHom.neg_apply, ha] at h3
  norm_num at h3

abbrev ZZ : AB := AddCommGrpCat.of ℤ

theorem ne_fst : ¬ HEq (M1.fst ZZ ZZ) (M2.fst ZZ ZZ) := by
  intro h
  have h' : pr1 ZZ ZZ = 𝟙 _ ≫ pr1 ZZ ZZ ≫ (negIso _).hom := eq_of_heq h
  exact neq (pr1 ZZ ZZ) (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ) rfl h'

theorem ne_right : ¬ HEq (M1.rightUnitor ZZ).hom (M2.rightUnitor ZZ).hom := by
  intro h
  have h' : pr1 ZZ (AddCommGrpCat.of PUnit.{1}) =
      𝟙 _ ≫ pr1 ZZ (AddCommGrpCat.of PUnit.{1}) ≫ (negIso _).hom := eq_of_heq h
  exact neq (pr1 ZZ (AddCommGrpCat.of PUnit.{1})) (((1 : ℤ), PUnit.unit) : ℤ × PUnit.{1}) rfl h'

theorem ne_left : ¬ HEq (M1.leftUnitor ZZ).hom (M2.leftUnitor ZZ).hom := by
  intro h
  have h' : pr2 (AddCommGrpCat.of PUnit.{1}) ZZ =
      𝟙 _ ≫ pr2 (AddCommGrpCat.of PUnit.{1}) ZZ ≫ (negIso _).hom := eq_of_heq h
  exact neq (pr2 (AddCommGrpCat.of PUnit.{1}) ZZ) ((PUnit.unit, (1 : ℤ)) : PUnit.{1} × ℤ) rfl h'

theorem ne_assoc : ¬ HEq (M1.associator ZZ ZZ ZZ).hom (M2.associator ZZ ZZ ZZ).hom := by
  intro h
  have h' : (M1.associator ZZ ZZ ZZ).hom = (M2.associator ZZ ZZ ZZ).hom := eq_of_heq h
  have a1 : (M1.associator ZZ ZZ ZZ).hom ≫ pr1 ZZ (AddCommGrpCat.of (ZZ × ZZ))
      = pr1 (AddCommGrpCat.of (ZZ × ZZ)) ZZ ≫ pr1 ZZ ZZ :=
    @CartesianMonoidalCategory.associator_hom_fst AB _ M1 ZZ ZZ ZZ
  have a2 : (M2.associator ZZ ZZ ZZ).hom ≫
      (𝟙 _ ≫ pr1 ZZ (AddCommGrpCat.of (ZZ × ZZ)) ≫ (negIso _).hom)
      = (𝟙 _ ≫ pr1 (AddCommGrpCat.of (ZZ × ZZ)) ZZ ≫ (negIso _).hom) ≫
        (𝟙 _ ≫ pr1 ZZ ZZ ≫ (negIso _).hom) :=
    @CartesianMonoidalCategory.associator_hom_fst AB _ M2 ZZ ZZ ZZ
  have a3 := tw3 _ _ h' _ _ _ a1 a2
  exact neq (pr1 (AddCommGrpCat.of (ZZ × ZZ)) ZZ ≫ pr1 ZZ ZZ)
    ((((1 : ℤ), (0 : ℤ)), (0 : ℤ)) : (ℤ × ℤ) × ℤ) rfl a3

end OMA.W257

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory in
theorem OMA.W257.aux.{u, v} :
    OMA.S_mo_344767.CanChangeCoherence ∧
    ∀ (C : Type u) [Category.{v} C] (m : CartesianMonoidalCategory C)
      (n : MonoidalCategory C), OMA.S_mo_344767.SameTensor m.toMonoidalCategory n →
      ∃ k : CartesianMonoidalCategory C, k.toMonoidalCategory = n := by
  refine ⟨⟨OMA.W257.AB, inferInstance, OMA.W257.M1, OMA.W257.M2, ⟨OMA.W257.sameT, rfl⟩,
    ⟨_, OMA.W257.ne_left⟩, ⟨_, OMA.W257.ne_right⟩, ⟨_, _, _, OMA.W257.ne_assoc⟩,
    ⟨_, _, OMA.W257.ne_fst⟩⟩, ?_⟩
  intro C _ m n h
  exact OMA.W257.part2 C m n h.1 h.2

theorem OMA.solution : type_of% @OMA.S_mo_344767.main := OMA.W257.aux
