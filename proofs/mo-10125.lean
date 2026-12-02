import OMAStatements.S_mo_10125

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u v

namespace MoPoints

abbrev D := PowerSeries (ULift.{u} ℚ)
abbrev K := FractionRing D.{u}
abbrev B := TrivSqZeroExt D.{u} K.{u}

instance : IsLocalRing B.{u} := by
  constructor
  intro a b hab
  have h : a.fst + b.fst = 1 := congrArg TrivSqZeroExt.fst hab
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h with h | h
  · exact Or.inl (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h)
  · exact Or.inr (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h)

noncomputable def t : B.{u} := TrivSqZeroExt.inl PowerSeries.X
noncomputable def z : B.{u} := TrivSqZeroExt.inr 1

lemma t_nonunit : ¬ IsUnit t.{u} := by
  intro h
  have hu : IsUnit (PowerSeries.X : D.{u}) :=
    (TrivSqZeroExt.isUnit_iff_isUnit_fst (R := D.{u}) (M := K.{u}) (x := t)).mp h
  have hcc := (PowerSeries.isUnit_iff_constantCoeff (R := ULift.{u} ℚ)).mp hu
  simp at hcc

lemma z_nonzero : z.{u} ≠ 0 := by
  intro h
  have hh := congrArg TrivSqZeroExt.snd h
  change (1 : K.{u}) = 0 at hh
  exact one_ne_zero hh

lemma kills {S : Type v} [CommRing S] (h : B.{u} →+* S)
    (ht : IsNilpotent (h t)) : h z = 0 := by
  obtain ⟨n, hn⟩ := ht
  have hX : algebraMap D.{u} K.{u} (PowerSeries.X : D.{u}) ≠ 0 := by
    simp
  let w : K.{u} := (algebraMap D.{u} K.{u} PowerSeries.X ^ n)⁻¹
  have hw : t.{u} ^ n * TrivSqZeroExt.inr w = z.{u} := by
    have he : t.{u} ^ n = TrivSqZeroExt.inl ((PowerSeries.X : D.{u}) ^ n) := by
      simp [t, ← TrivSqZeroExt.algebraMap_eq_inl]
    rw [he]
    calc
      _ = (TrivSqZeroExt.inr ((PowerSeries.X ^ n : D.{u}) • w) : B.{u}) :=
        TrivSqZeroExt.inl_mul_inr (R := D.{u}) (M := K.{u}) _ _
      _ = z := by
        have hh : (PowerSeries.X ^ n : D.{u}) • w = 1 := by
          calc
            _ = algebraMap D.{u} K.{u} (PowerSeries.X ^ n) * w := Algebra.smul_def _ _
            _ = 1 := by simp [w, hX]
        exact congrArg (TrivSqZeroExt.inr (R := D.{u})) hh
  calc
    h z = h (t ^ n * TrivSqZeroExt.inr w) := congrArg h hw.symm
    _ = h (t ^ n) * h (TrivSqZeroExt.inr w) := h.map_mul _ _
    _ = 0 := by
      have hzero : h (t ^ n) = 0 := (h.map_pow t n).trans hn
      rw [hzero, zero_mul]

abbrev pt : TopCat.{u} := TopCat.of PUnit.{u+1}

noncomputable instance (U : Opens pt.{u}) : Decidable ((PUnit.unit : pt.{u}) ∈ U) := Classical.propDecidable _

noncomputable def ptSh (C : CommRingCat.{u}) : TopCat.Sheaf CommRingCat pt :=
  skyscraperSheaf (X := pt) PUnit.unit C

lemma pt_specializes (x : pt.{u}) : (PUnit.unit : pt.{u}) ⤳ x := by
  cases x
  exact specializes_rfl

noncomputable def ptStalk (C : CommRingCat.{u}) (x : pt.{u}) :
    (ptSh C).presheaf.stalk x ≅ C :=
  skyscraperPresheafStalkOfSpecializes (X := pt) PUnit.unit C (pt_specializes x)

noncomputable def X (C : CommRingCat.{u}) [IsLocalRing C] : LocallyRingedSpace.{u} where
  carrier := pt
  presheaf := (ptSh C).presheaf
  IsSheaf := (ptSh C).property
  isLocalRing x := (ptStalk C x).commRingCatIsoToRingEquiv.symm.isLocalRing

lemma pt_top (C : CommRingCat.{u}) :
    (skyscraperPresheaf (X := pt) PUnit.unit C).obj (op ⊤) = C := by
  rw [skyscraperPresheaf_obj]
  exact if_pos (show (PUnit.unit : pt.{u}) ∈ (⊤ : Opens pt.{u}) from trivial)

noncomputable abbrev S (R : CommRingCat.{u}) := Spec.toLocallyRingedSpace.obj (op R)
abbrev G (T : LocallyRingedSpace.{u}) := LocallyRingedSpace.Γ.obj (op T)

noncomputable def e (C : CommRingCat.{u}) [IsLocalRing C] : C ≅ G (X C) := eqToIso (pt_top C).symm

lemma e_germ (C : CommRingCat.{u}) [IsLocalRing C] (x : X C) :
    (e C).hom ≫ (X C).presheaf.germ ⊤ x trivial ≫ (ptStalk C x).hom = 𝟙 C := by
  have h : (X C).presheaf.germ ⊤ x trivial ≫ (ptStalk C x).hom = (e C).inv :=
    germ_skyscraperPresheafStalkOfSpecializes_hom (X := pt) PUnit.unit C (pt_specializes x) ⊤ trivial
  exact (congrArg (fun k => (e C).hom ≫ k) h).trans (e C).hom_inv_id

lemma germ_nat (T : LocallyRingedSpace.{u}) (R : CommRingCat.{u}) (p : S R ⟶ T) (x : S R) :
    LocallyRingedSpace.Γ.map p.op ≫ (S R).presheaf.germ ⊤ x trivial =
    T.presheaf.germ ⊤ (p.base x) trivial ≫ p.stalkMap x :=
  (LocallyRingedSpace.stalkMap_germ p ⊤ x trivial).symm

lemma nonunit_to_germ (C : CommRingCat.{u}) [IsLocalRing C] (b : C) (hb : ¬ IsUnit b)
    (R : CommRingCat.{u}) (p : S R ⟶ X C) (x : S R) :
    ¬ IsUnit (((e C).hom ≫ LocallyRingedSpace.Γ.map p.op ≫ (S R).presheaf.germ ⊤ x trivial) b) := by
  rw [germ_nat]
  intro h
  have h' := IsUnit.of_map (p.stalkMap x).hom _ h
  have h'' := h'.map (ptStalk C (p.base x)).hom.hom
  apply hb
  have hh : ((e C).hom ≫ (X C).presheaf.germ ⊤ (p.base x) trivial ≫ (ptStalk C (p.base x)).hom) b = b :=
    congrArg (fun (k : C ⟶ C) => k b) (e_germ C (p.base x))
  exact Eq.mp (congrArg IsUnit hh) h''

lemma nil_of_germs (R : CommRingCat.{u}) (a : G (S R))
    (ha : ∀ x : S R, ¬ IsUnit ((S R).presheaf.germ ⊤ x trivial a)) :
    IsNilpotent a := by
  let E : R ≅ G (S R) := StructureSheaf.globalSectionsIso R
  obtain ⟨r, hr⟩ := E.commRingCatIsoToRingEquiv.surjective a
  have hr' : E.hom r = a := hr
  rw [← hr'] at ha ⊢
  apply IsNilpotent.map (f := E.hom.hom)
  rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
  intro I hI
  let p : PrimeSpectrum R := ⟨I, hI⟩
  by_contra hn
  apply ha p
  have hcomp : E.hom ≫ (S R).presheaf.germ ⊤ p trivial = StructureSheaf.toStalk R p :=
    StructureSheaf.algebraMap_germ (R := R) ⊤ p trivial
  have he := congrArg (fun (f : R ⟶ (S R).presheaf.stalk p) => f r) hcomp
  change IsUnit ((E.hom ≫ (S R).presheaf.germ ⊤ p trivial) r)
  rw [he]
  letI : p.asIdeal.IsPrime := hI
  letI := StructureSheaf.IsLocalization.to_stalk R p
  exact IsLocalization.map_units (M := p.asIdeal.primeCompl) ((Spec.structureSheaf R).presheaf.stalk p) ⟨r, hn⟩

lemma adj_nat (T W : LocallyRingedSpace.{u}) (q : W ⟶ T) (A : CommRingCat.{u}) (h : A ⟶ G T) :
    q ≫ (ΓSpec.locallyRingedSpaceAdjunction.homEquiv T (op A)) h.op =
    (ΓSpec.locallyRingedSpaceAdjunction.homEquiv W (op A)) (h ≫ LocallyRingedSpace.Γ.map q.op).op := by
  rw [← ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_left]
  rfl

lemma nonfaithful_of_killed (T : LocallyRingedSpace.{u}) (C : CommRingCat.{u}) (E : C ≅ G T)
    (b : C) (hb : b ≠ 0)
    (h : ∀ (R : CommRingCat.{u}) (p : S R ⟶ T), (E.hom ≫ LocallyRingedSpace.Γ.map p.op) b = 0) :
    ∃ (Y : LocallyRingedSpace.{u}) (f g : T ⟶ Y), f ≠ g ∧ ∀ (R : CommRingCat.{u}) (p : S R ⟶ T), p ≫ f = p ≫ g := by
  let A := CommRingCat.of (Polynomial C)
  let ev (c : C) : A ⟶ C := CommRingCat.ofHom (Polynomial.evalRingHom c)
  let F (c : C) := (ΓSpec.locallyRingedSpaceAdjunction.homEquiv T (op A)) (ev c ≫ E.hom).op
  refine ⟨S A, F b, F 0, ?_, ?_⟩
  · intro hfg
    have hop := (ΓSpec.locallyRingedSpaceAdjunction.homEquiv T (op A)).injective hfg
    have hu := congrArg Quiver.Hom.unop hop
    have hc : ev b = ev 0 := (cancel_mono E.hom).mp hu
    apply hb
    have he := congrArg (fun (k : A ⟶ C) => k Polynomial.X) hc
    change Polynomial.eval b Polynomial.X = Polynomial.eval 0 Polynomial.X at he
    simpa using he
  · intro R p
    change p ≫ (ΓSpec.locallyRingedSpaceAdjunction.homEquiv T (op A)) (ev b ≫ E.hom).op =
      p ≫ (ΓSpec.locallyRingedSpaceAdjunction.homEquiv T (op A)) (ev 0 ≫ E.hom).op
    rw [adj_nat, adj_nat]
    congr 1
    apply Quiver.Hom.unop_inj
    simp only [Quiver.Hom.unop_op, Category.assoc]
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      change (E.hom ≫ LocallyRingedSpace.Γ.map p.op) (Polynomial.eval b (Polynomial.C c)) =
        (E.hom ≫ LocallyRingedSpace.Γ.map p.op) (Polynomial.eval 0 (Polynomial.C c))
      simp
    · let k := E.hom ≫ LocallyRingedSpace.Γ.map p.op
      change k (Polynomial.eval b Polynomial.X) = k (Polynomial.eval 0 Polynomial.X)
      simpa only [Polynomial.eval_X] using (h R p).trans (k.hom.map_zero).symm

lemma result : ∃ (T Y : LocallyRingedSpace.{u}) (f g : T ⟶ Y), f ≠ g ∧
    ∀ (R : CommRingCat.{u}) (p : S R ⟶ T), p ≫ f = p ≫ g := by
  let C := CommRingCat.of B.{u}
  refine ⟨X C, nonfaithful_of_killed (X C) C (e C) z z_nonzero ?_⟩
  intro R p
  apply kills ((e C).hom ≫ LocallyRingedSpace.Γ.map p.op).hom
  apply nil_of_germs R
  intro x
  have h := nonunit_to_germ C t t_nonunit R p x
  exact h

end MoPoints

theorem OMA.solution : type_of% @OMA.S_mo_10125.main := by
  exact MoPoints.result
