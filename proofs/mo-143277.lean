import OMAStatements.S_mo_143277

open CategoryTheory CategoryTheory.Limits
namespace OMA.Mo143277
universe u v
abbrev G := Multiplicative (ZMod 2 × ZMod 2)
abbrev C := Action FintypeCat.{0} G
abbrev S := Action FintypeCat.Skeleton.{0} G
abbrev L := ULiftHom.{v} (ULift.{u} S)
noncomputable def smallEquiv : L.{u,v} ≌ C :=
  (ULiftHomULiftCategory.equiv S).symm.trans (FintypeCat.Skeleton.equivalence.mapAction G)

lemma mapReg {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    [PreservesColimitsOfShape WalkingParallelPair F] {X Y : A} (f : X ⟶ Y)
    [IsRegularEpi f] : IsRegularEpi (F.map f) := by
  obtain ⟨⟨r⟩⟩ := (inferInstance : IsRegularEpi f)
  exact ⟨⟨⟨_, F.map r.left, F.map r.right, _,
    isColimitCoforkMapOfIsColimit F r.w r.isColimit⟩⟩⟩

lemma reflectReg {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    [PreservesLimitsOfShape WalkingCospan F] [ReflectsColimitsOfShape WalkingParallelPair F]
    {X Y : A} (f : X ⟶ Y) [HasPullback f f]
    [IsRegularEpi (F.map f)] : IsRegularEpi f := by
  have k := IsPullback.of_hasPullback f f
  let c : IsColimit (Cofork.ofπ (F.map f) (k.map F).w) :=
    (show IsKernelPair (F.map f) (F.map (pullback.fst f f)) (F.map (pullback.snd f f))
     from k.map F).toCoequalizer'
  exact ⟨⟨⟨_, _, _, k.w, isColimitOfIsColimitCoforkMap F k.w c⟩⟩⟩

abbrev U : C ⥤ Type := Action.forget FintypeCat.{0} G ⋙ FintypeCat.incl

lemma regSurj {X Y : C} (f : X ⟶ Y) : IsRegularEpi f ↔ Function.Surjective (fun x => f.hom x) := by
  constructor
  · intro hf
    have := mapReg U f
    exact surjective_of_epi (U.map f)
  · intro hf
    have : Epi (U.map f) := (epi_iff_surjective _).2 hf
    have : IsRegularEpi (U.map f) := IsRegularEpiCategory.regularEpiOfEpi _
    exact reflectReg U f

lemma regC : OMA.S_mo_143277.IsRegularCategory C := by
  refine ⟨inferInstance, fun _ _ _ _ => inferInstance, ?_⟩
  intro P X Y Z p q f g h hf
  apply (regSurj q).2
  change Function.Surjective (fun y => (U.map q) y)
  intro y
  obtain ⟨x, hx⟩ := (regSurj f).1 hf ((U.map g) y)
  obtain ⟨z, _, hz⟩ := Types.exists_of_isPullback (h.map U) x y hx
  exact ⟨z, hz⟩

lemma regularOfEquiv {A B : Type*} [Category A] [Category B] (E : A ≌ B)
    [HasCoequalizers B] (hB : OMA.S_mo_143277.IsRegularCategory B) :
    OMA.S_mo_143277.IsRegularCategory A := by
  have : HasFiniteLimits B := hB.1
  have : HasFiniteLimits A := by
    constructor
    intro J _ _
    constructor
    intro K
    exact hasLimit_of_created K E.functor
  have : HasCoequalizers A := by
    constructor
    intro K
    exact hasColimit_of_created K E.functor
  refine ⟨inferInstance, fun _ _ _ _ => inferInstance, ?_⟩
  intro P X Y Z p q f g hp hf
  have : IsRegularEpi (E.functor.map q) := hB.2.2 _ _ _ _ (hp.map E.functor) (mapReg E.functor f)
  exact reflectReg E.functor q

def a : G := Multiplicative.ofAdd (1, 0)
def b : G := Multiplicative.ofAdd (0, 1)
def act (A : C) (g : G) (x : A.V) : A.V := (A.ρ g).asHom x
lemma act_one (A : C) (x : A.V) : act A 1 x = x := by
  rw [act, map_one]
  rfl
lemma act_mul (A : C) (g h : G) (x : A.V) : act A (g * h) x = act A g (act A h x) := by
  rw [act, map_mul]
  rfl
lemma act_hom {A B : C} (f : A ⟶ B) (g : G) (x : A.V) :
    f.hom (act A g x) = act B g (f.hom x) :=
  ConcreteCategory.congr_hom (f.comm g) x

def good (A : C) (x : A.V) : Prop := act A a x = x ∨ act A b x = x
def P : ObjectProperty C := fun A => ∀ x, good A x
abbrev D := P.FullSubcategory

lemma good_map {A B : C} (f : A ⟶ B) {x : A.V} (h : good A x) : good B (f.hom x) := by
  rcases h with h | h
  · exact Or.inl ((act_hom f a x).symm.trans (congrArg (fun x => f.hom x) h))
  · exact Or.inr ((act_hom f b x).symm.trans (congrArg (fun x => f.hom x) h))

lemma good_act {A : C} (g : G) {x : A.V} (hx : good A x) : good A (act A g x) := by
  rcases hx with hx | hx
  · left
    rw [← act_mul, mul_comm a g, act_mul, hx]
  · right
    rw [← act_mul, mul_comm b g, act_mul, hx]

def cut (A : C) : C where
  V := FintypeCat.of { x : A.V // good A x }
  ρ := {
    toFun := fun g => End.of (FintypeCat.homMk (fun x => ⟨act A g x.val, good_act g x.property⟩))
    map_one' := by apply FintypeCat.hom_ext; intro x; exact Subtype.ext (act_one A x.val)
    map_mul' := by
      intro g h; apply FintypeCat.hom_ext; intro x
      exact Subtype.ext (act_mul A g h x.val) }

def cutD (A : C) : D := ⟨cut A, fun x => by
  rcases x.property with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)⟩
def R : C ⥤ D where
  obj := cutD
  map f := ObjectProperty.homMk {
    hom := FintypeCat.homMk (fun x => ⟨f.hom x.val, good_map f x.property⟩)
    comm := by intro g; apply FintypeCat.hom_ext; intro x
               exact Subtype.ext (act_hom f g x.val) }

def adj : P.ι ⊣ R := Adjunction.mkOfUnitCounit {
  unit := {
    app := fun X => ObjectProperty.homMk {
      hom := FintypeCat.homMk (fun x => ⟨x, X.property x⟩)
      comm := by intro g; apply FintypeCat.hom_ext; intro x; rfl }
    naturality := by intros; rfl }
  counit := {
    app := fun A => { hom := FintypeCat.homMk Subtype.val
                      comm := by intro g; apply FintypeCat.hom_ext; intro x; rfl }
    naturality := by intros; rfl }
  left_triangle := by ext; rfl
  right_triangle := by ext; rfl }

noncomputable abbrev tr (φ : (ZMod 2 × ZMod 2) →+ ZMod 2) : C where
  V := FintypeCat.of (ZMod 2)
  ρ := {
    toFun := fun g => End.of (FintypeCat.homMk (fun x => φ g.toAdd + x))
    map_one' := by
      apply FintypeCat.hom_ext; intro x
      change φ 0 + x = x
      simp
    map_mul' := by
      intro g h; apply FintypeCat.hom_ext; intro x
      change φ (g.toAdd + h.toAdd) + x = φ g.toAdd + (φ h.toAdd + x)
      rw [map_add, add_assoc] }

noncomputable abbrev X : D := ⟨tr (AddMonoidHom.fst _ _), fun x => Or.inr (zero_add (x : ZMod 2))⟩
noncomputable abbrev Y : D := ⟨tr (AddMonoidHom.snd _ _), fun x => Or.inl (zero_add (x : ZMod 2))⟩
abbrev Z : D := ⟨Action.trivial G (FintypeCat.of PUnit), fun _ => Or.inl (Subsingleton.elim (α := PUnit) _ _)⟩
abbrev O : D := ⟨Action.trivial G (FintypeCat.of PEmpty), fun x => nomatch x⟩

lemma homDExt {A B : D} {f g : A ⟶ B} (h : ∀ x, f.hom.hom x = g.hom.hom x) : f = g := by
  apply P.ι.map_injective
  exact Action.hom_ext _ _ (FintypeCat.hom_ext _ _ h)

lemma evalEq {A B : D} {f g : A ⟶ B} (e : f = g) (x : A.obj.V) : f.hom.hom x = g.hom.hom x :=
  congrArg (fun k : A ⟶ B => k.hom.hom x) e

def toZ (A : D) : A ⟶ Z := ObjectProperty.homMk {
  hom := FintypeCat.homMk (fun _ => PUnit.unit)
  comm := by intro g; apply FintypeCat.hom_ext; intro x; rfl }

def fromO (A : D) : O ⟶ A := ObjectProperty.homMk {
  hom := FintypeCat.homMk PEmpty.elim
  comm := by intro g; apply FintypeCat.hom_ext; intro x; cases x }

lemma emptyOfBoth {A : D} (p : A ⟶ X) (q : A ⟶ Y) (x : A.obj.V) : False := by
  rcases A.property x with h | h
  · have e := (act_hom p.hom a x).symm.trans (congrArg (fun y => p.hom.hom y) h)
    change (1 : ZMod 2) + p.hom.hom x = p.hom.hom x at e
    exact one_ne_zero (add_right_cancel (e.trans (zero_add _).symm))
  · have e := (act_hom q.hom b x).symm.trans (congrArg (fun y => q.hom.hom y) h)
    change (1 : ZMod 2) + q.hom.hom x = q.hom.hom x at e
    exact one_ne_zero (add_right_cancel (e.trans (zero_add _).symm))

lemma badSquare : IsPullback (fromO X) (fromO Y) (toZ X) (toZ Y) := by
  have w : fromO X ≫ toZ X = fromO Y ≫ toZ Y := homDExt fun x => nomatch x
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ w) (PullbackCone.IsLimit.mk w ?_ ?_ ?_ ?_)
  · intro s
    exact ObjectProperty.homMk {
      hom := FintypeCat.homMk (fun x => (emptyOfBoth s.fst s.snd x).elim)
      comm := by intro g; apply FintypeCat.hom_ext; intro x; exact (emptyOfBoth s.fst s.snd x).elim }
  · intro s
    exact homDExt fun x => (emptyOfBoth s.fst s.snd x).elim
  · intro s
    exact homDExt fun x => (emptyOfBoth s.fst s.snd x).elim
  · intro s m _ _
    exact homDExt fun x => (emptyOfBoth s.fst s.snd x).elim

noncomputable def shift : X ⟶ X := ObjectProperty.homMk {
  hom := FintypeCat.homMk (fun x => (x : ZMod 2) + 1)
  comm := by
    intro g; apply FintypeCat.hom_ext; intro x
    change (g.toAdd.1 + (x : ZMod 2)) + 1 = g.toAdd.1 + (x + 1)
    exact add_assoc _ _ _ }

lemma regularToZ : IsRegularEpi (toZ X) := by
  have w : (𝟙 X) ≫ toZ X = shift ≫ toZ X := homDExt fun _ => rfl
  refine ⟨⟨⟨X, 𝟙 X, shift, w, ?_⟩⟩⟩
  refine Cofork.IsColimit.mk' _ (fun s => ?_)
  have h : ∀ t : ZMod 2, s.π.hom.hom t = s.π.hom.hom (0 : ZMod 2) := by
    intro t
    have h01 : s.π.hom.hom (0 : ZMod 2) = s.π.hom.hom (1 : ZMod 2) :=
      evalEq s.condition (0 : ZMod 2)
    have ht : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases ht t with rfl | rfl
    · rfl
    · exact h01.symm
  let k : Z ⟶ s.pt := ObjectProperty.homMk {
    hom := FintypeCat.homMk (fun _ => s.π.hom.hom (0 : ZMod 2))
    comm := by
      intro g; apply FintypeCat.hom_ext; intro x
      exact (h (g.toAdd.1 + 0)).symm.trans (act_hom s.π.hom g (0 : ZMod 2)) }
  refine ⟨k, ?_, ?_⟩
  · exact homDExt fun x => (h x).symm
  · intro m hm
    apply homDExt
    intro x
    cases x
    exact evalEq hm (0 : ZMod 2)

lemma notEpiFromO : ¬ Epi (fromO Y) := by
  intro h
  let k : Y ⟶ Y := ObjectProperty.homMk {
    hom := FintypeCat.homMk (fun x => (x : ZMod 2) + 1)
    comm := by
      intro g; apply FintypeCat.hom_ext; intro x
      change (g.toAdd.2 + (x : ZMod 2)) + 1 = g.toAdd.2 + (x + 1)
      exact add_assoc _ _ _ }
  have e : 𝟙 Y = k := (cancel_epi (fromO Y)).1 (homDExt fun x => nomatch x)
  have e' : (0 : ZMod 2) = 1 := evalEq e (0 : ZMod 2)
  exact zero_ne_one e'

noncomputable def liftedAdj : (P.ι ⋙ (smallEquiv.{u,v}).inverse) ⊣ ((smallEquiv.{u,v}).functor ⋙ R) :=
  adj.comp (smallEquiv.symm.toAdjunction)

end OMA.Mo143277

open OMA.Mo143277 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143277.main) := by
  intro h
  let A := L
  let E : A ≌ C := smallEquiv
  let F := P.ι ⋙ E.inverse
  let T := E.functor ⋙ R
  let B : F ⊣ T := liftedAdj
  let W := (MorphismProperty.isomorphisms D).inverseImage T
  have : W.HasRightCalculusOfFractions := B.hasRightCalculusOfFractions'
  have : T.IsLocalization W := B.isLocalization_rightAdjoint'
  have hW := h A W (regularOfEquiv E regC)
  let K := (Localization.uniq T W.Q W).functor
  have : IsRegularEpi (toZ X) := regularToZ
  have : IsRegularEpi (K.map (fromO Y)) := hW.2.2 _ _ _ _ (badSquare.map K) (mapReg K _)
  exact notEpiFromO (K.epi_of_epi_map (inferInstance : Epi (K.map (fromO Y))))
