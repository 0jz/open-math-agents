import OMAStatements.S_mo_267294

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry
open OMA.S_mo_267294

universe u

namespace GillamPoint

abbrev point : TopCat.{u} := TopCat.of PUnit.{u+1}

noncomputable abbrev base {X : TopCat.{u}} (x : X) : point ⟶ X :=
  TopCat.ofHom (ContinuousMap.const _ x)

noncomputable abbrev pb {T X : TopCat.{u}} (i : T ⟶ X) :=
  TopCat.Presheaf.pullback CommRingCat i ⋙ presheafToSheaf (Opens.grothendieckTopology T) CommRingCat

noncomputable def adj {T X : TopCat.{u}} (i : T ⟶ X) :
    pb i ⊣ sheafToPresheaf (Opens.grothendieckTopology T) CommRingCat ⋙ TopCat.Presheaf.pushforward CommRingCat i :=
  (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat i).comp
    (sheafificationAdjunction (Opens.grothendieckTopology T) CommRingCat)

noncomputable abbrev rs {X : LocallyRingedSpace.{u}} (x : X) : RingedSpace.{u} :=
  let S := (pb (base (X := X.carrier) x)).obj X.presheaf
  { carrier := point, presheaf := S.obj, IsSheaf := S.property }

noncomputable abbrev pi0 {X : LocallyRingedSpace.{u}} (x : X) :
    (rs x).toPresheafedSpace ⟶ X.toPresheafedSpace :=
  ⟨base (X := X.carrier) x, (adj (base (X := X.carrier) x)).unit.app X.presheaf⟩

lemma iso_pi0 {X : LocallyRingedSpace.{u}} (x : X) (t : point.{u}) :
    IsIso ((pi0 x).stalkMap t) := by
  let i := base (X := X.carrier) x
  let P := (TopCat.Presheaf.pullback CommRingCat i).obj X.presheaf
  let η := toSheafify (Opens.grothendieckTopology point) P
  have hη : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat t).map η) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso t CommRingCat P
  have eq : (pi0 x).stalkMap t = (TopCat.Presheaf.stalkPullbackIso CommRingCat i X.presheaf t).hom ≫
      (TopCat.Presheaf.stalkFunctor CommRingCat t).map η := by
    refine TopCat.Presheaf.stalk_hom_ext X.presheaf (x := i t) ?_
    intro U hU
    let V := (Opens.map i).obj U
    have ht : t ∈ V := hU
    rw [PresheafedSpace.stalkMap_germ (pi0 x) U t hU]
    have hg := TopCat.Presheaf.germ_stalkPullbackHom_assoc CommRingCat i X.presheaf t U hU
      ((TopCat.Presheaf.stalkFunctor CommRingCat t).map η)
    have hh := TopCat.Presheaf.stalkFunctor_map_germ V t ht η
    refine (?_ : _ = _) |>.trans hg.symm
    change ((adj i).unit.app X.presheaf).app (op U) ≫ (rs x).presheaf.germ V t ht =
      _ ≫ P.germ V t ht ≫ (TopCat.Presheaf.stalkFunctor CommRingCat t).map η
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (fun m => ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat i).unit.app X.presheaf).app (op U) ≫ m) hh.symm
  exact eq ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hη

noncomputable abbrev space {X : LocallyRingedSpace.{u}} (x : X) : LocallyRingedSpace.{u} :=
  { rs x with
    isLocalRing := fun t => by
      have := iso_pi0 x t
      exact (inv ((pi0 x).stalkMap t)).hom.domain_isLocalRing }

noncomputable abbrev π {X : LocallyRingedSpace.{u}} (x : X) : (space x).toRingedSpace ⟶ X.toRingedSpace :=
  InducedCategory.homMk (pi0 x)

noncomputable def system (X : LocallyRingedSpace.{u}) (x : X) : PrimeSystem X.toRingedSpace :=
  fun y => {p | y = x ∧ p = IsLocalRing.closedPoint (X.presheaf.stalk y)}

lemma closed {X : LocallyRingedSpace.{u}} (x y : X) : IsClosed (system X x y) := by
  by_cases h : y = x
  · simpa [system, h] using IsLocalRing.isClosed_singleton_closedPoint (X.presheaf.stalk y)
  · simp [system, h]

lemma admissible {X : LocallyRingedSpace.{u}} (x : X) : IsAdmissible (system X x) (space x) (π x) := by
  intro t
  have := iso_pi0 x t
  have : IsLocalRing ((rs x).presheaf.stalk t) := (space x).isLocalRing t
  exact ⟨rfl, IsLocalRing.comap_closedPoint ((pi0 x).stalkMap t).hom⟩

abbrev toPoint (Y : RingedSpace.{u}) : Y.carrier ⟶ point := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)

lemma ringed_factor {X : LocallyRingedSpace.{u}} (x : X) (Y : RingedSpace.{u})
    (f : Y.toPresheafedSpace ⟶ X.toPresheafedSpace) (hf : f.base = toPoint Y ≫ base (X := X.carrier) x) :
    ∃! g : Y.toPresheafedSpace ⟶ (rs x).toPresheafedSpace, g ≫ pi0 x = f := by
  let i := base (X := X.carrier) x
  let k := toPoint Y
  let B : Sheaf (Opens.grothendieckTopology point) CommRingCat :=
    (TopCat.Sheaf.pushforward CommRingCat k).obj Y.sheaf
  let A := X.presheaf
  rcases f with ⟨b, c⟩
  change b = k ≫ i at hf
  subst b
  let e := (adj i).homEquiv A B
  let d := e.symm c
  have hd := ((adj i).homEquiv_unit (f := d)).symm.trans (e.apply_symm_apply c)
  refine ⟨⟨k, d.hom⟩, ?_, ?_⟩
  · change PresheafedSpace.Hom.mk (k ≫ i) _ = PresheafedSpace.Hom.mk (k ≫ i) c
    exact congrArg (PresheafedSpace.Hom.mk (k ≫ i)) hd
  · intro g hg
    rcases g with ⟨b, s⟩
    have hb : b = k := by ext t
    subst b
    let d' : (pb i).obj A ⟶ B := ⟨s⟩
    suffices hdd : d' = d by
      exact congrArg (fun a : (pb i).obj A ⟶ B =>
        (⟨k, a.hom⟩ : Y.toPresheafedSpace ⟶ (rs x).toPresheafedSpace)) hdd
    apply e.injective
    refine ((adj i).homEquiv_unit (f := d')).trans (?_ : _ = c) |>.trans (e.apply_symm_apply c).symm
    change PresheafedSpace.Hom.mk (k ≫ i) _ = PresheafedSpace.Hom.mk (k ≫ i) c at hg
    injection hg

lemma localization {X : LocallyRingedSpace.{u}} (x : X) :
    IsGillamLocalization (system X x) (space x) (π x) := by
  refine ⟨admissible x, ?_⟩
  intro Y f hf
  have hb : f.hom.base = toPoint Y.toRingedSpace ≫ base (X := X.carrier) x := by
    ext y
    exact (hf y).1
  obtain ⟨g, hg, hu⟩ := ringed_factor x Y.toRingedSpace f.hom hb
  have hloc (y : Y) : IsLocalHom (g.stalkMap y).hom := by
    have hh := (hf y).2
    have hff : IsLocalHom (f.hom.stalkMap y).hom := (IsLocalRing.isLocalHom_iff_comap_closedPoint _).mpr hh
    have he : IsLocalHom ((g ≫ pi0 x).stalkMap y).hom := by rw [hg]; exact hff
    rw [PresheafedSpace.stalkMap.comp] at he
    have := iso_pi0 x (g.base y)
    have hc : IsLocalHom ((pi0 x).stalkMap (g.base y) ≫ g.stalkMap y).hom := he
    have hd : IsLocalHom ((inv ((pi0 x).stalkMap (g.base y))) ≫
          ((pi0 x).stalkMap (g.base y) ≫ g.stalkMap y)).hom := inferInstance
    simpa only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] using hd
  refine ⟨⟨g, hloc⟩, ?_, ?_⟩
  · exact congrArg InducedCategory.homMk hg
  · intro a ha
    apply LocallyRingedSpace.Hom.ext'
    exact hu a.toHom (congrArg InducedCategory.Hom.hom ha)

lemma sub_stalk (L : LocallyRingedSpace.{u}) (hL : ∀ a b : L, a = b)
    (hl : Scheme.forgetToLocallyRingedSpace.essImage L) (t : L) :
    Subsingleton (PrimeSpectrum (L.presheaf.stalk t)) := by
  obtain ⟨S, ⟨e⟩⟩ := hl
  change S.toLocallyRingedSpace ≅ L at e
  let j := e.hom
  let k := e.inv
  have hs (a b : S) : a = b := by
    have hk (y : S) : k.base (j.base y) = y :=
      congrArg (fun f : S.toLocallyRingedSpace ⟶ S.toLocallyRingedSpace => f.base y) e.hom_inv_id
    exact (hk a).symm.trans ((congrArg (fun z : L => k.base z) (hL (j.base a) (j.base b))).trans (hk b))
  let y : S := k.base t
  have hsub (a b : PrimeSpectrum (S.presheaf.stalk y)) : a = b :=
    (S.fromSpecStalk y).isEmbedding.injective (hs _ _)
  have hi : IsIso (k.stalkMap t) := by infer_instance
  let E := (asIso (k.stalkMap t)).commRingCatIsoToRingEquiv
  exact ⟨fun a b => (PrimeSpectrum.homeomorphOfRingEquiv E.symm).injective (hsub _ _)⟩

abbrev R := ULift.{u} ℤ
noncomputable abbrev X := Spec (CommRingCat.of R.{u})

noncomputable def p : PrimeSpectrum R.{u} :=
  PrimeSpectrum.comap ((Int.castRingHom (ZMod 2)).comp ULift.ringEquiv.toRingHom) ⊥

lemma hp : (2 : R.{u}) ∈ (p.{u}).asIdeal := by
  change (2 : ZMod 2) ∈ (⊥ : Ideal (ZMod 2))
  exact Ideal.mem_bot.mpr (by decide)

lemma nebot (p : PrimeSpectrum R.{u}) (hp : (2 : R.{u}) ∈ p.asIdeal) :
    Nontrivial (PrimeSpectrum (X.{u}.presheaf.stalk p)) := by
  let S := X.{u}.presheaf.stalk p
  letI : Algebra R S := (StructureSheaf.toStalk R p).hom.toAlgebra
  have hl : IsLocalization p.asIdeal.primeCompl S :=
    inferInstanceAs (IsLocalization.AtPrime ((Spec.structureSheaf R).presheaf.stalk p) p.asIdeal)
  let q : PrimeSpectrum R.{u} := PrimeSpectrum.comap ULift.ringEquiv.toRingHom (⊥ : PrimeSpectrum ℤ)
  have hq (a : R.{u}) (ha : a ∈ q.asIdeal) : a = 0 := by
    change ULift.ringEquiv a ∈ (⊥ : Ideal ℤ) at ha
    exact ULift.ringEquiv.injective ((Ideal.mem_bot.mp ha).trans (map_zero _).symm)
  have hs (z : PrimeSpectrum R.{u}) (hz : z.asIdeal ≤ p.asIdeal) :
      z ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) := by
    rw [PrimeSpectrum.localization_comap_range S p.asIdeal.primeCompl]
    exact Set.disjoint_left.mpr (fun a ha hb => ha (hz hb))
  obtain ⟨a, ha⟩ := hs q (fun z hz => hq z hz ▸ p.asIdeal.zero_mem)
  obtain ⟨b, hb⟩ := hs p le_rfl
  refine ⟨⟨a,b, fun he => ?_⟩⟩
  have he' : q = p := ha.symm.trans (he ▸ hb)
  rw [← he'] at hp
  have hzero := congrArg ULift.down (hq 2 hp)
  exact (by decide : (2 : ℤ) ≠ 0) hzero

lemma contra (S : Scheme.{u}) (x : S) (h : Nontrivial (PrimeSpectrum (S.presheaf.stalk x)))
    (hS : Scheme.forgetToLocallyRingedSpace.essImage (space (X := S.toLocallyRingedSpace) x)) : False := by
  let L := space (X := S.toLocallyRingedSpace) x
  let t : point.{u} := PUnit.unit
  have hs := sub_stalk L (fun a b => Subsingleton.elim (α := point) a b) hS t
  have he := iso_pi0 (X := S.toLocallyRingedSpace) x t
  let E : S.presheaf.stalk x ≅ L.presheaf.stalk t :=
    @asIso _ _ _ _ ((pi0 (X := S.toLocallyRingedSpace) x).stalkMap t) he
  let F : PrimeSpectrum (S.presheaf.stalk x) ≃ₜ PrimeSpectrum (L.presheaf.stalk t) :=
    PrimeSpectrum.homeomorphOfRingEquiv E.commRingCatIsoToRingEquiv
  obtain ⟨a,b,hn⟩ := h.exists_pair_ne
  exact hn (F.injective (hs.elim (F a) (F b)))

end GillamPoint

open GillamPoint

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267294.main) := by
  intro h
  let S := X
  let x : S := p
  have hS := (h S (system S.toLocallyRingedSpace x) (space (X := S.toLocallyRingedSpace) x)
    (π (X := S.toLocallyRingedSpace) x) (localization (X := S.toLocallyRingedSpace) x)).2
      (closed (X := S.toLocallyRingedSpace) x)
  exact contra S x (nebot p hp) hS