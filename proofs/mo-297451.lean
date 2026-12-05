import OMAStatements.S_mo_297451

open CategoryTheory CategoryTheory.Limits
universe u v w z w' z'
namespace MO297451

inductive ZeroCat (V : Type v) : Type u where
  | star

variable {V : Type v}

instance : Category.{v} (ZeroCat.{u} V) where
  Hom _ _ := ULift.{v} Bool
  id _ := ⟨true⟩
  comp f g := ⟨f.down && g.down⟩
  id_comp := by rintro _ _ ⟨a⟩; cases a <;> rfl
  comp_id := by rintro _ _ ⟨a⟩; cases a <;> rfl
  assoc := by rintro _ _ _ _ ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl

def zero {a b : ZeroCat.{u} V} : a ⟶ b := ⟨false⟩

@[simp] lemma comp_zero {a b c : ZeroCat.{u} V} (f : a ⟶ b) : f ≫ zero (b := c) = zero := by
  obtain ⟨x⟩ := f
  cases x <;> rfl

@[simp] lemma zero_comp {a b c : ZeroCat.{u} V} (f : b ⟶ c) : zero (a := a) ≫ f = zero := rfl

instance : IsFiltered (ZeroCat.{u} V) where
  nonempty := ⟨.star⟩
  cocone_objs _ _ := ⟨.star, zero, zero, trivial⟩
  cocone_maps := by intros; exact ⟨.star, zero, by simp⟩

def zeroDiagram : ZeroCat.{v} V ⥤ ZeroCat.{u} V where
  obj _ := .star
  map f := f

lemma commonFactor {C : Type u} [Category.{v} C] {X : Ind C} {a b : C}
    (f : Ind.yoneda.obj a ⟶ X) (g : Ind.yoneda.obj b ⟶ X) :
    ∃ (c : C) (p : a ⟶ c) (q : b ⟶ c) (k : Ind.yoneda.obj c ⟶ X),
      Ind.yoneda.map p ≫ k = f ∧ Ind.yoneda.map q ≫ k = g := by
  obtain ⟨c,p,q,-⟩ := IsFilteredOrEmpty.cocone_objs (CostructuredArrow.mk f) (CostructuredArrow.mk g)
  exact ⟨c.left, p.left, q.left, c.hom, CostructuredArrow.w p, CostructuredArrow.w q⟩

lemma yonedaToInd {C : Type u} [Category.{v} C] (X : Ind C) :
    ∃ c : C, Nonempty (Ind.yoneda.obj c ⟶ X) := by
  obtain ⟨a⟩ := IsFiltered.nonempty (C := CostructuredArrow Ind.yoneda X)
  exact ⟨a.left, ⟨a.hom⟩⟩

lemma zeroInitial : ∃ Z : Ind (ZeroCat.{u} V), Nonempty (IsInitial Z) := by
  let D : ZeroCat.{v} V ⥤ Ind (ZeroCat.{u} V) := zeroDiagram ⋙ Ind.yoneda
  let a : ZeroCat.{u} V := .star
  let Y := Ind.yoneda.obj a
  let e : Y ⟶ Y := Ind.yoneda.map (zero : a ⟶ a)
  have hfixed (X : Ind (ZeroCat.{u} V)) (f g : Y ⟶ X) : e ≫ f = e ≫ g := by
    obtain ⟨b,p,q,k,hp,hq⟩ := commonFactor f g
    rw [← hp, ← hq, ← Category.assoc, ← Category.assoc]
    simp [e, ← Functor.map_comp]
  have hex (X : Ind (ZeroCat.{u} V)) : Nonempty (colimit D ⟶ X) := by
    obtain ⟨b,⟨f⟩⟩ := yonedaToInd X
    cases b
    let c : Cocone D := {
      pt := X
      ι := {
        app := fun _ => e ≫ f
        naturality := by
          intro i j k
          change (Ind.yoneda.map (show a ⟶ a from k)) ≫ e ≫ f = (e ≫ f) ≫ 𝟙 X
          simp [e, ← Category.assoc, ← Functor.map_comp] } }
    exact ⟨colimit.desc D c⟩
  refine ⟨colimit D, ⟨IsInitial.ofUniqueHom (fun X => (hex X).some) (fun X f => ?_)⟩⟩
  apply colimit.hom_ext
  intro j
  have hj : e ≫ colimit.ι D j = colimit.ι D j := colimit.w D (zero : j ⟶ j)
  simpa [← Category.assoc, hj] using
    hfixed X (colimit.ι D j ≫ f) (colimit.ι D j ≫ (hex X).some)

inductive OneCat (W : Type z) : Type w where
  | star

variable {W : Type z}

instance : Category.{z} (OneCat.{w} W) where
  Hom _ _ := PUnit.{z+1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance (a b : OneCat.{w} W) : Subsingleton (a ⟶ b) := by
  change Subsingleton PUnit
  infer_instance

lemma oneYonedaUnique (a : OneCat.{w} W) (X : Ind (OneCat.{w} W)) :
    Nonempty (Unique (Ind.yoneda.obj a ⟶ X)) := by
  obtain ⟨b,⟨g⟩⟩ := yonedaToInd X
  let f : Ind.yoneda.obj a ⟶ X := Ind.yoneda.map (show a ⟶ b from PUnit.unit) ≫ g
  refine ⟨⟨⟨f⟩, fun h => ?_⟩⟩
  change h = f
  obtain ⟨c,p,q,k,hp,hq⟩ := commonFactor h f
  rw [← hp, ← hq, Subsingleton.elim p q]

lemma oneIndUnique (X Y : Ind (OneCat.{w} W)) : Nonempty (Unique (X ⟶ Y)) := by
  let D := X.presentation.F ⋙ Ind.yoneda
  let i : colimit D ≅ X := X.colimitPresentationCompYoneda
  let U (j : X.presentation.I) : Unique (D.obj j ⟶ Y) :=
    (oneYonedaUnique (X.presentation.F.obj j) Y).some
  let c : Cocone D := {
    pt := Y
    ι := {
      app := fun j => (U j).default
      naturality := fun j _ _ => ((U j).uniq _).trans ((U j).uniq _).symm } }
  refine ⟨⟨⟨i.inv ≫ colimit.desc D c⟩, fun f => ?_⟩⟩
  apply (cancel_epi i.hom).mp
  apply colimit.hom_ext
  intro j
  exact ((U j).uniq _).trans ((U j).uniq _).symm

lemma preservesToOne {A : Type u} [Category.{v} A] {H : Type w'} [Category.{z'} H]
    (F : A ⥤ Ind (OneCat.{w} W)) (K : H ⥤ A) :
    F.PreservesLeftKanExtension K Ind.yoneda := by
  let (X Y : Ind (OneCat.{w} W)) : Unique (X ⟶ Y) := (oneIndUnique X Y).some
  refine ⟨fun E α _ => ⟨⟨IsInitial.ofUniqueHom (fun S => ?_) (fun S f => ?_)⟩⟩⟩
  · exact StructuredArrow.homMk
      { app := fun _ => default
        naturality := fun _ _ _ => Subsingleton.elim _ _ }
      (by ext a; exact Subsingleton.elim _ _)
  · ext a
    exact Subsingleton.elim _ _

lemma counter (h : ∀ (G : Type u) (G' : Type w) [Category.{v} G] [Category.{z} G']
    (F : Ind G ⥤ Ind G') (L : Ind G' ⥤ Ind G), (L ⊣ F) →
    (∀ (H : Type w') [Category.{z'} H] (K : H ⥤ Ind G),
      F.PreservesLeftKanExtension K (@Ind.yoneda H _)) →
    ∃ (T : G' ⥤ G) (η : @Ind.yoneda G' _ ⋙ L ⟶ T ⋙ @Ind.yoneda G _),
      ∀ S : G' ⥤ G, Function.Bijective
        (fun θ : T ⟶ S => η ≫ Functor.whiskerRight θ (@Ind.yoneda G _))) : False := by
  let G := ZeroCat.{u} PUnit.{v+1}
  let G' := OneCat.{w} PUnit.{z+1}
  let Z' : Ind G' := Ind.yoneda.obj OneCat.star
  have hz : ∃ Z : Ind G, Nonempty (IsInitial Z) := zeroInitial
  obtain ⟨Z,⟨hZ⟩⟩ := hz
  let F : Ind G ⥤ Ind G' := (Functor.const _).obj Z'
  let L : Ind G' ⥤ Ind G := (Functor.const _).obj Z
  let (X Y : Ind G') : Unique (X ⟶ Y) := (oneIndUnique X Y).some
  let (Y : Ind G) : Unique (Z ⟶ Y) := ⟨⟨hZ.to Y⟩, fun _ => hZ.hom_ext _ _⟩
  have adj : L ⊣ F := Adjunction.mkOfHomEquiv {
    homEquiv := fun X Y => Equiv.ofUnique (Z ⟶ Y) (X ⟶ Z')
    homEquiv_naturality_left_symm := by intros; exact hZ.hom_ext _ _
    homEquiv_naturality_right := by intros; apply Subsingleton.elim }
  obtain ⟨T,η,hT⟩ := h G G' F L adj (fun H _ K => preservesToOne F K)
  let θ : T ⟶ T := {
    app := fun _ => zero
    naturality := by
      intro a b f
      change T.map f ≫ (zero : T.obj b ⟶ T.obj b) = zero ≫ T.map f
      exact (comp_zero (T.map f)).trans (zero_comp (T.map f)).symm }
  have ht : θ = 𝟙 T := (hT T).injective (by
    apply NatTrans.ext
    funext a
    exact hZ.hom_ext _ _)
  have ha := congrArg (fun f : T ⟶ T => f.app OneCat.star) ht
  change (⟨false⟩ : ULift.{v} Bool) = ⟨true⟩ at ha
  cases ha

end MO297451

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297451.main) := by
  exact MO297451.counter
