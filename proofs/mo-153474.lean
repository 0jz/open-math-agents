import OMAStatements.S_mo_153474

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits TopCat TopologicalSpace
universe u
namespace OMA.S_mo_153474

abbrev G := Lex (ℕ →₀ ℤ)
abbrev H := HahnSeries G (ULift.{u} ℚ)
noncomputable def av : AddValuation H.{u} (WithTop G) := HahnSeries.addVal _ _
noncomputable def VR : ValuationSubring H.{u} := av.toValuation.valuationSubring
noncomputable abbrev R := ↥(VR.{u})

lemma memVR (x : H.{u}) : x ∈ VR ↔ 0 ≤ av x := by
  rw [VR, Valuation.mem_valuationSubring_iff]
  rfl

lemma unitR (x : R.{u}) : IsUnit x ↔ av x.val = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    have h := congrArg (fun y : R.{u} => av y.val) a.val_inv
    change av (a.val.val * a.inv.val) = av 1 at h
    rw [AddValuation.map_mul, AddValuation.map_one] at h
    have hp := (memVR a.inv.val).mp a.inv.property
    have hq := (memVR a.val.val).mp a.val.property
    apply le_antisymm _ hq
    calc
      _ = av a.val.val + 0 := (add_zero _).symm
      _ ≤ av a.val.val + av a.inv.val := add_le_add_right hp _
      _ = 0 := h
  · intro hx
    have hn : x.val ≠ 0 := by
      intro h
      simp [h] at hx
    have hi : x.val⁻¹ ∈ VR := by
      rw [memVR]
      have h := av.map_mul x.val x.val⁻¹
      rw [mul_inv_cancel₀ hn, av.map_one, hx, zero_add] at h
      exact h.le
    exact ⟨⟨x, ⟨x.val⁻¹, hi⟩, Subtype.ext (mul_inv_cancel₀ hn),
      Subtype.ext (inv_mul_cancel₀ hn)⟩, rfl⟩

noncomputable def basisV (i : ℕ) : G := toLex (Finsupp.single i 1)

lemma basisV_pos (i : ℕ) : 0 < basisV i := by
  apply Finsupp.Lex.lt_iff.mpr
  refine ⟨i, ?_, ?_⟩
  · intro j hj
    change (0 : ℕ →₀ ℤ) j = Finsupp.single i 1 j
    rw [Finsupp.single_apply, if_neg hj.ne.symm, Finsupp.zero_apply]
  · change (0 : ℕ →₀ ℤ) i < Finsupp.single i 1 i
    simp

lemma basisV_small {v : G} (hv : 0 < v) : ∃ i : ℕ, ∀ n : ℕ, n • basisV i < v := by
  obtain ⟨i, hi, hp⟩ := Finsupp.Lex.lt_iff.mp hv
  have hz (j : ℕ) (h : i+1 ≠ j) (n : ℕ) : (ofLex (n • basisV (i+1))) j = 0 := by
    change (n • (Finsupp.single (i+1) 1 : ℕ →₀ ℤ)) j = 0
    rw [Finsupp.smul_apply, Finsupp.single_apply, if_neg h, smul_zero]
  refine ⟨i+1, fun n => Finsupp.Lex.lt_iff.mpr ⟨i, ?_, ?_⟩⟩
  · intro j hj
    rw [hz j (by omega)]
    exact hi j hj
  · rw [hz i (by omega)]
    exact hp

noncomputable def elt (i : ℕ) : R.{u} :=
  ⟨HahnSeries.single (basisV i) 1, by
    rw [memVR, av, HahnSeries.addVal_apply, HahnSeries.orderTop_single one_ne_zero]
    exact WithTop.coe_le_coe.mpr (basisV_pos i).le⟩

lemma elt_val (i : ℕ) : av (elt i : R.{u}).val = (basisV i : WithTop G) :=
  HahnSeries.orderTop_single one_ne_zero

lemma elt_nonunit (i : ℕ) : ¬ IsUnit (elt i : R.{u}) := by
  rw [unitR, elt_val]
  exact (WithTop.coe_lt_coe.mpr (basisV_pos i)).ne'

lemma elt_nonzero (i : ℕ) : (elt i : R.{u}) ≠ 0 := by
  intro h
  have hh := elt_val.{u} i
  rw [h] at hh
  change av (0 : H.{u}) = _ at hh
  simp at hh

lemma nonunit_dvd {x : R.{u}} (hx : ¬ IsUnit x) (h0 : x ≠ 0) :
    ∃ b : R.{u}, ¬ IsUnit b ∧ ∀ n : ℕ, b ^ n ∣ x := by
  have h0' : x.val ≠ 0 := fun h => h0 (Subtype.ext h)
  have hv := HahnSeries.addVal_apply_of_ne (x := x.val) h0'
  change av x.val = _ at hv
  rw [unitR, hv] at hx
  have hp : 0 < x.val.order := by
    have hh := (memVR x.val).mp x.property
    rw [hv] at hh
    exact lt_of_le_of_ne (WithTop.coe_le_coe.mp hh) (fun e => hx (congrArg some e.symm))
  obtain ⟨i, hi⟩ := basisV_small hp
  refine ⟨elt i, elt_nonunit i, fun n => ?_⟩
  have hb : ((elt i : R.{u}).val ^ n) ≠ 0 := pow_ne_zero _ (fun hh => elt_nonzero i (Subtype.ext hh))
  have hval : av ((elt i : R.{u}).val ^ n) = ((n • basisV i : G) : WithTop G) := by
    rw [av.map_pow, elt_val, WithTop.coe_nsmul]
  let y : H.{u} := x.val / (elt i : R.{u}).val ^ n
  have he : y * (elt i : R.{u}).val ^ n = x.val := div_mul_cancel₀ _ hb
  have hle : av ((elt i : R.{u}).val ^ n) ≤ av x.val := by
    rw [hval, hv]
    exact WithTop.coe_le_coe.mpr (hi n).le
  have hy : y ∈ VR := by
    rw [memVR]
    rw [← he, av.map_mul, hval] at hle
    exact (WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp (by simpa only [zero_add] using hle)
  exact ⟨⟨y, hy⟩, Subtype.ext (by simpa [mul_comm] using he.symm)⟩

abbrev glob (T : LocallyRingedSpace.{u}) : CommRingCat.{u} := T.presheaf.obj (op ⊤)
abbrev globMap {T U : LocallyRingedSpace.{u}} (f : T ⟶ U) : glob U ⟶ glob T := f.c.app (op ⊤)
lemma glob_comp {T U V : LocallyRingedSpace.{u}} (f : T ⟶ U) (g : U ⟶ V) :
    globMap (f ≫ g) = globMap g ≫ globMap f := rfl

noncomputable def pt (D : CommRingCat.{u}) [IsLocalRing D] : LocallyRingedSpace.{u} := by
  classical
  refine { carrier := TopCat.of PUnit.{u+1}
           presheaf := skyscraperPresheaf PUnit.unit D
           IsSheaf := skyscraperPresheaf_isSheaf _ _
           isLocalRing := ?_ }
  intro x
  have e := skyscraperPresheafStalkOfSpecializes PUnit.unit D (y := x)
    (specializes_of_eq (Subsingleton.elim _ _))
  exact e.commRingCatIsoToRingEquiv.symm.isLocalRing

noncomputable def ptΓ (D : CommRingCat.{u}) [IsLocalRing D] : glob (pt D) ≅ D := by
  classical
  exact eqToIso (if_pos (show PUnit.unit ∈ (⊤ : Opens (TopCat.of PUnit.{u+1})) from trivial))

noncomputable def ptStalk (D : CommRingCat.{u}) [IsLocalRing D] (x : pt D) :
    (pt D).presheaf.stalk x ≅ D := by
  classical
  change (skyscraperPresheaf (X := TopCat.of PUnit.{u+1}) PUnit.unit D).stalk x ≅ D
  exact skyscraperPresheafStalkOfSpecializes (X := TopCat.of PUnit.{u+1}) PUnit.unit D
    (y := x) (specializes_of_eq (Subsingleton.elim _ _))

lemma pt_germ (D : CommRingCat.{u}) [IsLocalRing D] (x : pt D) :
    (pt D).presheaf.Γgerm x ≫ (ptStalk D x).hom = (ptΓ D).hom := by
  classical
  exact germ_skyscraperPresheafStalkOfSpecializes_hom (X := TopCat.of PUnit.{u+1}) PUnit.unit D _ _ _

lemma pt_germ_eq (D : CommRingCat.{u}) [IsLocalRing D] (x : pt D) :
    (pt D).presheaf.Γgerm x = (ptΓ D).hom ≫ (ptStalk D x).inv :=
  (Iso.eq_comp_inv (ptStalk D x)).2 (pt_germ D x)

instance pt_germ_iso (D : CommRingCat.{u}) [IsLocalRing D] (x : pt D) :
    IsIso ((pt D).presheaf.Γgerm x) := by
  rw [pt_germ_eq]
  exact IsIso.comp_isIso' inferInstance inferInstance

noncomputable def ptBase (T : LocallyRingedSpace.{u}) (D : CommRingCat.{u}) [IsLocalRing D] :
    T.carrier ⟶ (pt D).carrier := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩

lemma pt_open (D : CommRingCat.{u}) [IsLocalRing D] (V : Opens (pt D)) : V = ⊤ ∨ V = ⊥ := by
  by_cases h : PUnit.unit ∈ V
  · left
    exact top_unique fun x _ => by cases x; exact h
  · right
    exact bot_unique fun x hx => False.elim (h (by cases x; exact hx))

lemma base_bot {T T' : TopCat} (f : T ⟶ T') : (Opens.map f).obj ⊥ = ⊥ := rfl

noncomputable def ptApp {T : LocallyRingedSpace.{u}} {D : CommRingCat.{u}} [IsLocalRing D]
    (r : D ⟶ glob T) (V : (Opens (pt D))ᵒᵖ) :
    (pt D).presheaf.obj V ⟶ T.presheaf.obj (op ((Opens.map (ptBase T D)).obj V.unop)) := by
  classical
  by_cases h : V = op ⊤
  · subst V
    exact (ptΓ D).hom ≫ r
  · have hb := (pt_open D V.unop).resolve_left (fun hh => h (by rw [← op_unop V, hh]))
    exact (T.sheaf.isTerminalOfEqEmpty (by rw [hb, base_bot])).from _

lemma ptApp_top {T : LocallyRingedSpace.{u}} {D : CommRingCat.{u}} [IsLocalRing D]
    (r : D ⟶ glob T) : ptApp r (op ⊤) = (ptΓ D).hom ≫ r := by
  classical
  simp [ptApp]

noncomputable def ptPreHom {T : LocallyRingedSpace.{u}} {D : CommRingCat.{u}} [IsLocalRing D]
    (r : D ⟶ glob T) : T.toPresheafedSpace ⟶ (pt D).toPresheafedSpace where
  base := ptBase T D
  c := { app := ptApp r
         naturality := by
           intro V W f
           rcases pt_open D W.unop with hw | hw
           · have hV : V.unop = ⊤ := top_unique (hw ▸ f.unop.le)
             have hVW : V = W := unop_injective (hV.trans hw.symm)
             subst V
             have hf : f = 𝟙 W := Subsingleton.elim _ _
             simp [hf]
           · exact (T.sheaf.isTerminalOfEqEmpty (by rw [hw, base_bot])).hom_ext _ _ }

lemma pt_pre_stalk {T : LocallyRingedSpace.{u}} {D : CommRingCat.{u}} [IsLocalRing D]
    (r : D ⟶ glob T) (x : T) :
    (ptPreHom r).stalkMap x = (ptStalk D ((ptPreHom r).base x)).hom ≫ r ≫ T.presheaf.Γgerm x := by
  let z : pt D := (ptPreHom r).base x
  apply (cancel_epi ((pt D).presheaf.Γgerm z)).mp
  calc
    _ = ((ptΓ D).hom ≫ r) ≫ T.presheaf.Γgerm x := by
      have hg := PresheafedSpace.stalkMap_germ (ptPreHom r) (⊤ : Opens (pt D)) x trivial
      exact hg.trans (congrArg (fun f : glob (pt D) ⟶ glob T => f ≫ T.presheaf.Γgerm x) (ptApp_top r))
    _ = _ := by
      change ((ptΓ D).hom ≫ r) ≫ T.presheaf.Γgerm x =
        (pt D).presheaf.Γgerm z ≫ (ptStalk D z).hom ≫ r ≫ T.presheaf.Γgerm x
      rw [Category.assoc, ← pt_germ D z, Category.assoc]

noncomputable def ptHom {T : LocallyRingedSpace.{u}} {D : CommRingCat.{u}} [IsLocalRing D]
    (r : D ⟶ glob T)
    (hr : ∀ x : T, IsLocalHom (r ≫ T.presheaf.Γgerm x).hom) : T ⟶ pt D := by
  refine ⟨ptPreHom r, fun x => ?_⟩
  rw [pt_pre_stalk]
  let := hr x
  infer_instance

lemma ptHom_top {T : LocallyRingedSpace.{u}} {D : CommRingCat.{u}} [IsLocalRing D]
    (r : D ⟶ glob T) (hr) : globMap (ptHom r hr) = (ptΓ D).hom ≫ r := ptApp_top r

lemma ptHom_ext {T : LocallyRingedSpace.{u}} {D : CommRingCat.{u}} [IsLocalRing D]
    {f g : T ⟶ pt D} (h : globMap f = globMap g) : f = g := by
  apply LocallyRingedSpace.Hom.ext'
  have hb : f.base = g.base := by
    apply TopCat.ext
    intro x
    exact @Subsingleton.elim PUnit.{u+1} _ _ _
  apply PresheafedSpace.Hom.ext _ _ hb
  ext1 V
  rcases pt_open D V with hV | hV
  · subst V
    change globMap f ≫ _ = globMap g
    have he : (Functor.whiskerRight (eqToHom (congrArg (fun b => (Opens.map b).op) hb))
        T.presheaf).app (op ⊤) = 𝟙 (glob T) := by
      simp only [Functor.whiskerRight_app, eqToHom_app]
      change T.presheaf.map (_ : op (⊤ : Opens T) ⟶ op ⊤) = _
      exact (congrArg T.presheaf.map (Subsingleton.elim _ (𝟙 (op (⊤ : Opens T))))).trans (T.presheaf.map_id _)
    exact (congrArg₂ CategoryStruct.comp h he).trans (Category.comp_id _)
  · exact (T.sheaf.isTerminalOfEqEmpty (by rw [hV, base_bot])).hom_ext _ _

lemma pt_local {T : LocallyRingedSpace.{u}} {D : CommRingCat.{u}} [IsLocalRing D]
    (f : T ⟶ pt D) (x : T) :
    IsLocalHom (((ptΓ D).inv ≫ globMap f) ≫ T.presheaf.Γgerm x).hom := by
  have hg : (pt D).presheaf.Γgerm (f.base x) ≫ f.stalkMap x =
      globMap f ≫ T.presheaf.Γgerm x := LocallyRingedSpace.stalkMap_germ f ⊤ x trivial
  rw [Category.assoc, ← hg, pt_germ_eq]
  simp only [Iso.inv_hom_id_assoc, Category.assoc]
  infer_instance

lemma affine_nil (A : Scheme.{u}) [IsAffine A]
    (s : glob A.toLocallyRingedSpace)
    (h : ∀ x : A, ¬ IsUnit (A.presheaf.Γgerm x s)) : IsNilpotent s := by
  apply nilpotent_iff_mem_prime.mpr
  intro I hI
  let p : PrimeSpectrum (glob A.toLocallyRingedSpace) := ⟨I, hI⟩
  let e := Scheme.forgetToLocallyRingedSpace.mapIso A.isoSpec
  let x := e.inv.base p
  have hp : e.hom.base x = p := LocallyRingedSpace.iso_inv_base_hom_base_apply e p
  change A.toLocallyRingedSpace.toΓSpecFun x = p at hp
  exact Classical.not_not.mp (fun hh => h x ((A.toLocallyRingedSpace.notMem_prime_iff_unit_in_stalk s x).mp (hp ▸ hh)))

noncomputable def specEquiv (T : LocallyRingedSpace.{u}) (D : CommRingCat.{u}) :
    (T ⟶ (Spec D).toLocallyRingedSpace) ≃ (D ⟶ glob T) :=
  (ΓSpec.locallyRingedSpaceAdjunction.homEquiv T (op D)).symm.trans
    ⟨Quiver.Hom.unop, Quiver.Hom.op, fun _ => rfl, fun _ => rfl⟩

lemma specEquiv_apply {T : LocallyRingedSpace.{u}} {D : CommRingCat.{u}}
    (f : T ⟶ (Spec D).toLocallyRingedSpace) :
    specEquiv T D f = (Scheme.ΓSpecIso D).inv ≫ globMap f := by
  exact congrArg Quiver.Hom.unop (Adjunction.homEquiv_symm_apply ΓSpec.locallyRingedSpaceAdjunction T (op D) f)

lemma pt_not_scheme (D : CommRingCat.{u}) [IsLocalRing D] [IsDomain D]
    (a : D) (h0 : a ≠ 0) (ha : ¬ IsUnit a) (Z : Scheme.{u}) :
    ¬ Nonempty (pt D ≅ Z.toLocallyRingedSpace) := by
  rintro ⟨e⟩
  let z : Z := e.hom.base PUnit.unit
  have hz (x : Z) : x = z := by
    have h := LocallyRingedSpace.iso_inv_base_hom_base_apply e x
    have hh : e.inv.base x = PUnit.unit := @Subsingleton.elim PUnit.{u+1} _ _ _
    exact h.symm.trans (congrArg (fun y : pt D => e.hom.base y) hh)
  obtain ⟨U, hU, hzU, _⟩ := exists_isAffineOpen_mem_and_subset (X := Z) (U := ⊤) (x := z) trivial
  have htop : U = ⊤ := top_unique fun x _ => hz x ▸ hzU
  have hA : IsAffine ((⊤ : Z.Opens).toScheme) := htop ▸ hU
  have ht : IsIso ((⊤ : Z.Opens).ι) := by
    rw [isIso_iff_isOpenImmersion_and_surjective, surjective_iff]
    refine ⟨inferInstance, ?_⟩
    intro x
    exact ⟨⟨x, trivial⟩, rfl⟩
  have hZ : IsAffine Z := IsAffine.of_isIso (inv ((⊤ : Z.Opens).ι))
  let E : (Spec D).toLocallyRingedSpace ≅ pt D :=
    Spec.toLocallyRingedSpace.mapIso ((LocallyRingedSpace.Γ.mapIso e.op) ≪≫ ptΓ D).op ≪≫
      (Scheme.forgetToLocallyRingedSpace.mapIso Z.isoSpec).symm ≪≫ e.symm
  let p : PrimeSpectrum D := ⟨⊥, Ideal.isPrime_bot⟩
  let q : PrimeSpectrum D := IsLocalRing.closedPoint D
  have hpq : p = q := by
    have h : E.hom.base p = E.hom.base q := @Subsingleton.elim PUnit.{u+1} _ _ _
    exact (LocallyRingedSpace.iso_hom_base_inv_base_apply E p).symm.trans
      ((congrArg (fun y : pt D => E.inv.base y) h).trans
        (LocallyRingedSpace.iso_hom_base_inv_base_apply E q))
  apply h0
  have hx : a ∈ q.asIdeal := ha
  rw [← hpq] at hx
  exact Ideal.mem_bot.mp hx

noncomputable abbrev residueCat (D : CommRingCat.{u}) [IsLocalRing D] := CommRingCat.of (IsLocalRing.ResidueField D)
noncomputable abbrev qmap (D : CommRingCat.{u}) [IsLocalRing D] : D ⟶ residueCat D :=
  CommRingCat.ofHom (IsLocalRing.residue D)

noncomputable def resToPt (D : CommRingCat.{u}) [IsLocalRing D] :
    (Spec (residueCat D)).toLocallyRingedSpace ⟶ pt D :=
  ptHom (qmap D ≫ (Scheme.ΓSpecIso (residueCat D)).inv) (fun x => by
    constructor
    intro a ha
    apply (IsLocalRing.residue_ne_zero_iff_isUnit a).mp
    intro hh
    have he : ((qmap D ≫ (Scheme.ΓSpecIso (residueCat D)).inv) ≫
        (Spec (residueCat D)).presheaf.Γgerm x).hom a = 0 := by
      change (Spec (residueCat D)).presheaf.Γgerm x
        ((Scheme.ΓSpecIso (residueCat D)).inv (IsLocalRing.residue D a)) = 0
      rw [hh, map_zero, map_zero]
    exact not_isUnit_zero (he ▸ ha))

lemma glob_resToPt (D : CommRingCat.{u}) [IsLocalRing D] :
    globMap (resToPt D) = (ptΓ D).hom ≫ qmap D ≫ (Scheme.ΓSpecIso (residueCat D)).inv :=
  ptHom_top _ _

lemma kills_maximal (D : CommRingCat.{u}) [IsLocalRing D]
    (hd : ∀ a : D, ¬ IsUnit a → a ≠ 0 → ∃ b : D, ¬ IsUnit b ∧ ∀ n : ℕ, b ^ n ∣ a)
    (A : Scheme.{u}) [IsAffine A] (f : A.toLocallyRingedSpace ⟶ pt D)
    (a : D) (ha : a ∈ IsLocalRing.maximalIdeal D) :
    ((ptΓ D).inv ≫ globMap f) a = 0 := by
  let r := (ptΓ D).inv ≫ globMap f
  change r a = 0
  by_cases h0 : a = 0
  · simp [h0]
  obtain ⟨b, hb, hdiv⟩ := hd a ha h0
  have hnil : IsNilpotent (r b) := affine_nil A (r b) (fun x hx => by
    have := pt_local f x
    exact hb (IsLocalHom.map_nonunit (f := (r ≫ A.presheaf.Γgerm x).hom) b hx))
  obtain ⟨n, hn⟩ := hnil
  obtain ⟨c, hc⟩ := hdiv n
  change r.hom a = 0
  rw [hc, map_mul, map_pow]
  change (r b) ^ n * r c = 0
  rw [hn, zero_mul]

lemma point_bijective (D : CommRingCat.{u}) [IsLocalRing D]
    (hd : ∀ a : D, ¬ IsUnit a → a ≠ 0 → ∃ b : D, ¬ IsUnit b ∧ ∀ n : ℕ, b ^ n ∣ a)
    (A : Scheme.{u}) [IsAffine A] :
    Function.Bijective (fun f : A.toLocallyRingedSpace ⟶ (Spec (residueCat D)).toLocallyRingedSpace => f ≫ resToPt D) := by
  have hcomp (f : A.toLocallyRingedSpace ⟶ (Spec (residueCat D)).toLocallyRingedSpace) :
      globMap (f ≫ resToPt D) = (ptΓ D).hom ≫ qmap D ≫ specEquiv _ _ f := by
    rw [glob_comp, glob_resToPt, specEquiv_apply, Category.assoc, Category.assoc]
  constructor
  · intro f g hfg
    apply (specEquiv _ _).injective
    have e := congrArg (fun h : A.toLocallyRingedSpace ⟶ pt D => globMap h) hfg
    rw [hcomp, hcomp] at e
    have hh := (cancel_epi (ptΓ D).hom).mp e
    ext a
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective (R := D) a
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) b
  · intro f
    let r := (ptΓ D).inv ≫ globMap f
    let s : residueCat D ⟶ glob A.toLocallyRingedSpace :=
      CommRingCat.ofHom (Ideal.Quotient.lift (IsLocalRing.maximalIdeal D) r.hom
        (fun a ha => kills_maximal D hd A f a ha))
    have hs : qmap D ≫ s = r := by
      ext a
      rfl
    refine ⟨(specEquiv _ _).symm s, ptHom_ext ?_⟩
    rw [hcomp, Equiv.apply_symm_apply, hs]
    exact Iso.hom_inv_id_assoc (ptΓ D) _

lemma affinePoints_res (D : CommRingCat.{u}) [IsLocalRing D]
    (hd : ∀ a : D, ¬ IsUnit a → a ≠ 0 → ∃ b : D, ¬ IsUnit b ∧ ∀ n : ℕ, b ^ n ∣ a) :
    Nonempty (affinePoints.obj (pt D) ≅ affinePoints.obj (Spec (residueCat D)).toLocallyRingedSpace) := by
  let τ := affinePoints.map (resToPt D)
  have hi (A : AffineScheme.{u}ᵒᵖ) : IsIso (τ.app A) := by
    apply (CategoryTheory.isIso_iff_bijective _).mpr
    change Function.Bijective (fun f : (AffineScheme.forgetToScheme.obj A.unop).toLocallyRingedSpace ⟶
        (Spec (residueCat D)).toLocallyRingedSpace => f ≫ resToPt D)
    exact point_bijective D hd A.unop.obj
  have := NatIso.isIso_of_isIso_app τ
  exact ⟨(asIso τ).symm⟩

lemma not_ess : ¬ CategoryTheory.Functor.EssSurj affinePoints.{u} := by
  intro h
  let P : AffineScheme.{u}ᵒᵖ ⥤ Type u := (Functor.const _).obj (ULift.{u} Bool)
  obtain ⟨X, ⟨e⟩⟩ := h.mem_essImage P
  let A := AffineScheme.of (∅ : Scheme.{u})
  let E : ((∅ : LocallyRingedSpace.{u}) ⟶ X) ≃ ULift.{u} Bool := (e.app (op A)).toEquiv
  have he := E.symm.injective (Subsingleton.elim (E.symm ⟨false⟩) (E.symm ⟨true⟩))
  exact Bool.false_ne_true (congrArg ULift.down he)

lemma exists_example : ∃ (X : LocallyRingedSpace.{u}) (Y : Scheme.{u}),
    (∀ Z : Scheme.{u}, ¬ Nonempty (X ≅ Z.toLocallyRingedSpace)) ∧
    Nonempty (affinePoints.obj X ≅ affinePoints.obj Y.toLocallyRingedSpace) := by
  let D := CommRingCat.of R.{u}
  have : IsLocalRing D := inferInstanceAs (IsLocalRing R.{u})
  have : IsDomain D := inferInstanceAs (IsDomain R.{u})
  refine ⟨pt D, Spec (residueCat D), pt_not_scheme D (elt 0) (elt_nonzero 0) (elt_nonunit 0), ?_⟩
  exact affinePoints_res D (fun _ => nonunit_dvd)

end OMA.S_mo_153474

theorem OMA.solution : type_of% @OMA.S_mo_153474.main := by
  exact ⟨OMA.S_mo_153474.exists_example, OMA.S_mo_153474.not_ess⟩