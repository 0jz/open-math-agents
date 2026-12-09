import OMAStatements.S_mo_410700
import Mathlib

namespace OMA.Aux410700
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

section adj
variable {A CY CX CW : Type*} [Category A] [Category CY] [Category CX] [Category CW]

theorem C2 {Lk : CY ⥤ CX} {Pk : CX ⥤ CY} (ak : Lk ⊣ Pk) {Lh : CX ⥤ CW} {Ph : CW ⥤ CX}
    (ah : Lh ⊣ Ph) {Lm : CY ⥤ CW} (am : Lm ⊣ Ph ⋙ Pk) {F : CY} {G : CX} {H : CW}
    (g₁ : F ⟶ Pk.obj G) (g₂ : G ⟶ Ph.obj H) :
    (Adjunction.leftAdjointUniq (ak.comp ah) am).inv.app F ≫
      Lh.map ((ak.homEquiv _ _).symm g₁) ≫ (ah.homEquiv _ _).symm g₂ =
      (am.homEquiv _ _).symm (g₁ ≫ Pk.map g₂) := by
  apply (am.homEquiv _ _).injective
  rw [Equiv.apply_symm_apply, Adjunction.leftAdjointUniq_inv_app, Adjunction.homEquiv_unit,
    Functor.map_comp, Adjunction.unit_leftAdjointUniq_hom_app_assoc, ← Adjunction.homEquiv_unit,
    Adjunction.comp_homEquiv]
  simp only [Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]

theorem C1 {cY : A ⥤ CY} {ΓY : CY ⥤ A} (aY : cY ⊣ ΓY)
    {Lk : CY ⥤ CX} {Pk : CX ⥤ CY} (ak : Lk ⊣ Pk) {Lh : CX ⥤ CW} {Ph : CW ⥤ CX}
    (ah : Lh ⊣ Ph) {Lm : CY ⥤ CW} (am : Lm ⊣ Ph ⋙ Pk)
    {cX : A ⥤ CX} (aX : cX ⊣ Pk ⋙ ΓY) {cW : A ⥤ CW} (aW : cW ⊣ Ph ⋙ Pk ⋙ ΓY) (z : A) :
    (Adjunction.leftAdjointUniq (aX.comp ah) aW).inv.app z ≫
      Lh.map ((Adjunction.leftAdjointUniq (aY.comp ak) aX).inv.app z) ≫
        (Adjunction.leftAdjointUniq (ak.comp ah) am).hom.app (cY.obj z) =
      (Adjunction.leftAdjointUniq (aY.comp am) aW).inv.app z := by
  apply (aW.homEquiv _ _).injective
  refine Eq.trans ?_ (Adjunction.homEquiv_leftAdjointUniq_hom_app aW (aY.comp am) z).symm
  rw [Adjunction.leftAdjointUniq_inv_app, Adjunction.leftAdjointUniq_inv_app,
    Adjunction.homEquiv_unit, Functor.map_comp, Adjunction.unit_leftAdjointUniq_hom_app_assoc,
    ← Adjunction.homEquiv_unit, Adjunction.comp_homEquiv]
  simp only [Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_leftAdjointUniq_hom_app]
  have key : ak.unit.app (cY.obj z) ≫ Pk.map ((ah.homEquiv _ _)
      ((Adjunction.leftAdjointUniq (ak.comp ah) am).hom.app (cY.obj z))) =
      am.unit.app (cY.obj z) := by
    have := Adjunction.homEquiv_leftAdjointUniq_hom_app (ak.comp ah) am (cY.obj z)
    rw [Adjunction.comp_homEquiv] at this
    simpa only [Equiv.trans_apply, Adjunction.homEquiv_unit (adj := ak)] using this
  simp [Adjunction.comp_unit_app, ← key]
end adj


section ext
universe w
variable {C D E : Type*} [Category C] [Category D] [Category E] [Abelian C] [Abelian D] [Abelian E]
  [EnoughInjectives C] [HasExt.{w} C] [HasExt.{w} D] [HasExt.{w} E]
  (F : C ⥤ D) (G : D ⥤ E) (M : C ⥤ E) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [M.Additive] [PreservesFiniteLimits M] [PreservesFiniteColimits M]

theorem conjLem {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] {A A' B B' : C}
    (α : Ext.{w} A B 1) (β : Ext.{w} A' B' 1) (u : A ⟶ A') (v : B ≅ B')
    (h : α.comp (Ext.mk₀ v.hom) (add_zero 1) = (Ext.mk₀ u).comp β (zero_add 1)) :
    α = (Ext.mk₀ u).comp (β.comp (Ext.mk₀ v.inv) (add_zero 1)) (zero_add 1) := by
  rw [← Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (by lia), ← h,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id]

theorem L1 {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasExt.{w} C] [HasExt.{w} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {T : ShortComplex C} (h : T.ShortExact) {A : C} (a : A ⟶ T.X₃) :
    ((Ext.mk₀ a).comp h.extClass (zero_add 1)).mapExactFunctor F =
      (Ext.mk₀ (F.map a)).comp (h.map_of_exact F).extClass (zero_add 1) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass]
  rfl

theorem finLem {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] {A A' Q Q' B B' : C}
    (a : A ⟶ Q) (t : Q ⟶ Q') (u : A ⟶ A') (b : A' ⟶ Q') (x : Ext.{w} Q' B 1) (v : B ⟶ B')
    (h : a ≫ t = u ≫ b) :
    (Ext.mk₀ a).comp ((Ext.mk₀ t).comp (x.comp (Ext.mk₀ v) (add_zero 1)) (zero_add 1))
      (zero_add 1) =
    (Ext.mk₀ u).comp (((Ext.mk₀ b).comp x (zero_add 1)).comp (Ext.mk₀ v) (add_zero 1))
      (zero_add 1) := by
  rw [Ext.mk₀_comp_mk₀_assoc, h, ← Ext.mk₀_comp_mk₀_assoc, Ext.comp_assoc_of_third_deg_zero]

theorem Qlem (θ : F ⋙ G ≅ M) {X Y : C} (e : Ext.{w} X Y 1) :
    (e.mapExactFunctor F).mapExactFunctor G =
      (Ext.mk₀ (θ.hom.app X)).comp ((e.mapExactFunctor M).comp (Ext.mk₀ (θ.inv.app Y))
        (add_zero 1)) (zero_add 1) := by
  let S : ShortComplex C := ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y))
    (cokernel.condition _)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (S.exact_of_g_is_cokernel (cokernelIsCokernel _)) inferInstance inferInstance
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ X hS e
    (Ext.eq_zero_of_injective (n := 0) _) (zero_add 1)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective X S.X₃).2 x₃
  subst hx₃
  have h1 := hS.map_of_exact F
  have h2 := h1.map_of_exact G
  have h3 := hS.map_of_exact M
  let φ : (S.map F).map G ⟶ S.map M :=
    { τ₁ := θ.hom.app _, τ₂ := θ.hom.app _, τ₃ := θ.hom.app _
      comm₁₂ := (θ.hom.naturality S.f).symm
      comm₂₃ := (θ.hom.naturality S.g).symm }
  have nat := ShortComplex.ShortExact.extClass_naturality h2 h3 φ
  have ext1 : h2.extClass = (Ext.mk₀ (θ.hom.app S.X₃)).comp
      (h3.extClass.comp (Ext.mk₀ (θ.inv.app Y)) (add_zero 1)) (zero_add 1) := by
    exact conjLem _ _ _ (θ.app Y) nat
  rw [L1 F hS g, L1 M hS g]
  erw [L1 G h1 (F.map g)]
  erw [ext1]
  exact finLem _ _ _ _ _ _ (θ.hom.naturality g)


theorem L2 {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasExt.{w} C] [HasExt.{w} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {A B Z W : C} (c : A ⟶ B) (x : Ext.{w} B Z 1) (p : Z ⟶ W) :
    ((Ext.mk₀ c).comp (x.comp (Ext.mk₀ p) (add_zero 1)) (zero_add 1)).mapExactFunctor F =
      (Ext.mk₀ (F.map c)).comp ((x.mapExactFunctor F).comp (Ext.mk₀ (F.map p)) (add_zero 1))
        (zero_add 1) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀]

theorem L3 {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] {A A' B B' Z Z' W : C}
    (c : A ⟶ A') (c' : A' ⟶ B) (y : Ext.{w} B Z 1) (p' : Z ⟶ Z') (p : Z' ⟶ W) :
    (Ext.mk₀ c).comp ((((Ext.mk₀ c').comp (y.comp (Ext.mk₀ p') (add_zero 1)) (zero_add 1))).comp
      (Ext.mk₀ p) (add_zero 1)) (zero_add 1) =
    (Ext.mk₀ (c ≫ c')).comp ((y).comp (Ext.mk₀ (p' ≫ p)) (add_zero 1)) (zero_add 1) := by
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc]

theorem Pcomp (θ : F ⋙ G ≅ M) {ZY FY : C} {ZX GX : D} {ZW HW : E}
    (cZk : ZX ⟶ F.obj ZY) (cZh : ZW ⟶ G.obj ZX) (cZm : ZW ⟶ M.obj ZY)
    (φ₁ : F.obj FY ⟶ GX) (φ₂ : G.obj GX ⟶ HW) (φm : M.obj FY ⟶ HW)
    (hc : cZh ≫ G.map cZk ≫ θ.hom.app ZY = cZm) (hφ : θ.inv.app FY ≫ G.map φ₁ ≫ φ₂ = φm)
    (e : Ext.{w} ZY FY 1) :
    (Ext.mk₀ cZh).comp ((((Ext.mk₀ cZk).comp ((e.mapExactFunctor F).comp (Ext.mk₀ φ₁)
      (add_zero 1)) (zero_add 1)).mapExactFunctor G).comp (Ext.mk₀ φ₂) (add_zero 1)) (zero_add 1) =
    (Ext.mk₀ cZm).comp ((e.mapExactFunctor M).comp (Ext.mk₀ φm) (add_zero 1)) (zero_add 1) := by
  rw [L2 G cZk (e.mapExactFunctor F) φ₁, Qlem F G M θ e, ← hc, ← hφ]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc, Category.assoc]

end ext

end OMA.Aux410700

namespace OMA.Aux410700
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Opposite TopologicalSpace AlgebraicGeometry
open OMA.S_mo_410700
universe u

theorem pbFL {A B : TopCat.{u}} (f : A ⟶ B) :
    PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) := by
  dsimp [TopCat.Sheaf.pullback]
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

theorem pullH1_comp {X Y W : TopCat.{u}} (k : X ⟶ Y) (h : W ⟶ X) {F : AbelianSheaf Y}
    {G : AbelianSheaf X} {H : AbelianSheaf W}
    (g₁ : F ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat k).obj G)
    (g₂ : G ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat h).obj H) (e : H1 F) :
    pullH1 h g₂ (pullH1 k g₁ e) =
      pullH1 (h ≫ k) (g₁ ≫ (TopCat.Sheaf.pushforward AddCommGrpCat k).map g₂) e := by
  have := pbFL k
  have := pbFL h
  have := pbFL (h ≫ k)
  have := (TopCat.Sheaf.pullback AddCommGrpCat.{u} k).additive_of_preserves_binary_products
  have := (TopCat.Sheaf.pullback AddCommGrpCat.{u} h).additive_of_preserves_binary_products
  have := (TopCat.Sheaf.pullback AddCommGrpCat.{u} (h ≫ k)).additive_of_preserves_binary_products
  let ak := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} k
  let ah := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} h
  let am := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (h ≫ k)
  let aY := constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat.{u}
      (isTerminalTop : IsTerminal (⊤ : Opens Y))
  let aX := constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
      (isTerminalTop : IsTerminal (⊤ : Opens X))
  let aW := constantSheafAdj (Opens.grothendieckTopology W) AddCommGrpCat.{u}
      (isTerminalTop : IsTerminal (⊤ : Opens W))
  have hc := C1 aY ak ah am aX aW (AddCommGrpCat.of (ULift.{u} ℤ))
  have hφ := C2 ak ah am g₁ g₂
  have P := Pcomp (TopCat.Sheaf.pullback AddCommGrpCat.{u} k)
    (TopCat.Sheaf.pullback AddCommGrpCat.{u} h) (TopCat.Sheaf.pullback AddCommGrpCat.{u} (h ≫ k))
    (Adjunction.leftAdjointUniq (ak.comp ah) am) _ _ _ _ _ _ hc hφ e
  simp only [pullH1, AddMonoidHom.coe_comp, Function.comp_apply, Ext.bilinearComp_apply_apply,
    AddMonoidHom.flip_apply, Functor.mapExtAddHom_apply, constantPullback, Iso.app_hom, Iso.symm_hom]
  exact P

end OMA.Aux410700

namespace OMA.Aux410700
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Opposite TopologicalSpace AlgebraicGeometry
open OMA.S_mo_410700
universe u

theorem appLE_aux {W W' Z : Scheme.{u}} (b : W' ⟶ W) (q : W ⟶ Z) (V : W.Opens)
    (h : V ≤ q ⁻¹ᵁ ⊤) (h' : b ⁻¹ᵁ V ≤ (b ≫ q) ⁻¹ᵁ ⊤) (x : Γ(Z, ⊤)) :
    b.app V (q.appLE ⊤ V h x) = (b ≫ q).appLE ⊤ (b ⁻¹ᵁ V) h' x := by
  have : q.appLE ⊤ V h ≫ b.app V = (b ≫ q).appLE ⊤ (b ⁻¹ᵁ V) h' := by
    rw [Scheme.Hom.comp_appLE, Scheme.Hom.app_eq_appLE (f := b), Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.comp_appLE]
  exact congrArg (fun φ => φ.hom x) this

theorem E1 {k : Type u} [Field k] {W X Y : Scheme.{u}} (p : W ⟶ X) (q : W ⟶ (DualBase k).left)
    (f : X ⟶ Y) :
    (⟨Functor.whiskerRight f.c forgetToAdd.{u}⟩ : additiveStructureSheaf Y ⟶
        (TopCat.Sheaf.pushforward AddCommGrpCat f.base).obj (additiveStructureSheaf X)) ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat f.base).map (epsilonUnits p q) =
    epsilonUnits (p ≫ f) q := by
  apply Sheaf.hom_ext
  ext U a
  apply Units.ext
  change 1 + epsilonOn q (p ⁻¹ᵁ (f ⁻¹ᵁ U.unop)) * (p.app (f ⁻¹ᵁ U.unop)) ((f.app U.unop) a) =
    1 + epsilonOn q (p ⁻¹ᵁ (f ⁻¹ᵁ U.unop)) *
      (show Γ(W, p ⁻¹ᵁ (f ⁻¹ᵁ U.unop)) from ((p ≫ f).app U.unop) a)
  rw [Scheme.Hom.comp_app]
  rfl

theorem E2 {k : Type u} [Field k] {W W' Y : Scheme.{u}} (p : W ⟶ Y) (q : W ⟶ (DualBase k).left)
    (b : W' ⟶ W) :
    epsilonUnits p q ≫ (TopCat.Sheaf.pushforward AddCommGrpCat p.base).map
      (⟨Functor.whiskerRight b.c unitsToAdd.{u}⟩ : unitsSheaf W ⟶
        (TopCat.Sheaf.pushforward AddCommGrpCat b.base).obj (unitsSheaf W')) =
    epsilonUnits (b ≫ p) (b ≫ q) := by
  apply Sheaf.hom_ext
  ext U a
  apply Units.ext
  change (b.app (p ⁻¹ᵁ U.unop)) (1 + epsilonOn q (p ⁻¹ᵁ U.unop) * (p.app U.unop) a) =
    1 + epsilonOn (b ≫ q) (b ⁻¹ᵁ (p ⁻¹ᵁ U.unop)) *
      (show Γ(W', b ⁻¹ᵁ (p ⁻¹ᵁ U.unop)) from ((b ≫ p).app U.unop) a)
  rw [map_add, map_one, map_mul, Scheme.Hom.comp_app]
  congr 2
  unfold epsilonOn
  exact appLE_aux _ _ _ _ _ _

end OMA.Aux410700

namespace OMA.Aux410700
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Opposite TopologicalSpace AlgebraicGeometry
open scoped AlgebraicGeometry MonObj
open OMA.S_mo_410700
universe u

theorem epsKey {k : Type u} [Field k] {W Y : Scheme.{u}} (s s' : W ⟶ Y)
    (q q' : W ⟶ (DualBase k).left) (hs : s = s') (hq : q = q') (a : H1 (additiveStructureSheaf Y)) :
    pullH1 s.base (epsilonUnits s q) a = pullH1 s'.base (epsilonUnits s' q') a := by
  subst hs hq; rfl

theorem naturality {k : Type u} [Field k] {X Y : Over (FieldBase k)} (f : X ⟶ Y)
    (a : H1 (additiveStructureSheaf Y.left)) :
    infinitesimalClass X (pullbackOnStructureH1 f.left a) =
      pullbackOnPic (baseChangeMap f (𝟙 (DualBase k))) (infinitesimalClass Y a) := by
  let pX := pullback.fst X.hom (DualBase k).hom
  let qX := pullback.snd X.hom (DualBase k).hom
  let pY := pullback.fst Y.hom (DualBase k).hom
  let qY := pullback.snd Y.hom (DualBase k).hom
  let bcf := baseChangeMap f (𝟙 (DualBase k))
  have h1 : pX ≫ f.left = bcf ≫ pY := (pullback.lift_fst _ _ _).symm
  have h2 : qX = bcf ≫ qY := by
    simp only [bcf, baseChangeMap, qY, qX, pullback.lift_snd, Over.id_left, Category.comp_id]
  have c1 := pullH1_comp f.left.base pX.base
    (⟨Functor.whiskerRight f.left.c forgetToAdd.{u}⟩ : additiveStructureSheaf Y.left ⟶
        (TopCat.Sheaf.pushforward AddCommGrpCat f.left.base).obj (additiveStructureSheaf X.left))
    (epsilonUnits pX qX) a
  have c2 := pullH1_comp pY.base bcf.base (epsilonUnits pY qY)
    (⟨Functor.whiskerRight bcf.c unitsToAdd.{u}⟩ : unitsSheaf _ ⟶
        (TopCat.Sheaf.pushforward AddCommGrpCat bcf.base).obj (unitsSheaf _)) a
  have e1 := E1 pX qX f.left
  have e2 := E2 pY qY bcf
  have k1 := congrArg (fun (g : additiveStructureSheaf Y.left ⟶
    (TopCat.Sheaf.pushforward AddCommGrpCat (pX.base ≫ f.left.base)).obj (unitsSheaf _)) =>
      pullH1 (pX.base ≫ f.left.base) g a) e1
  have k2 := congrArg (fun (g : additiveStructureSheaf Y.left ⟶
    (TopCat.Sheaf.pushforward AddCommGrpCat (bcf.base ≫ pY.base)).obj (unitsSheaf _)) =>
      pullH1 (bcf.base ≫ pY.base) g a) e2
  have k3 := epsKey (pX ≫ f.left) (bcf ≫ pY) qX (bcf ≫ qY) h1 h2 a
  exact c1.trans (k1.trans (k3.trans (k2.symm.trans c2.symm)))

theorem infClass_inj {k : Type u} [Field k] {X : Over (FieldBase k)} [GrpObj X]
    (J : Jacobian X) (a b : H1 (additiveStructureSheaf X.left))
    (h : infinitesimalClass X a = infinitesimalClass X b) : a = b := by
  have ha := J.tangent_class (J.tangentCoordinates.symm a)
  have hb := J.tangent_class (J.tangentCoordinates.symm b)
  rw [Equiv.apply_symm_apply] at ha hb
  have h2 : J.represent (DualBase k) ((J.tangentCoordinates.symm a).val ≫ J.inclusion) =
      J.represent (DualBase k) ((J.tangentCoordinates.symm b).val ≫ J.inclusion) :=
    Subtype.ext (by rw [ha, hb, h])
  have h3 := (J.represent (DualBase k)).injective h2
  have := J.open_immersion
  have : Mono J.inclusion.left := IsOpenImmersion.mono _
  have : Mono J.inclusion := Over.mono_of_mono_left _
  have h4 := (cancel_mono J.inclusion).1 h3
  have h5 : J.tangentCoordinates.symm a = J.tangentCoordinates.symm b := Subtype.ext h4
  simpa using congrArg J.tangentCoordinates h5

end OMA.Aux410700

open CategoryTheory AlgebraicGeometry OMA.S_mo_410700 in
theorem OMA.solution : type_of% @OMA.S_mo_410700.main := by
  intro k _ _ X Y _ _ _ _ _ _ _ _ f _ _ JX JY dual _ hdual
  funext t
  apply OMA.Aux410700.infClass_inj JX
  rw [Function.comp_apply, Function.comp_apply, ← JX.tangent_class, OMA.Aux410700.naturality, ← JY.tangent_class]
  have := hdual (DualBase k) t.val
  simpa [differential] using this
