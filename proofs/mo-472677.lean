import OMAStatements.S_mo_472677
import Mathlib

namespace OMA.W262b
open CategoryTheory CategoryTheory.Limits

lemma mono_inj {X Y : FGModuleCat.{0} ℚ} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.hom := by
  have : Mono ((forget₂ (FGModuleCat ℚ) (ModuleCat ℚ)).map f) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

lemma inj (E : PUnit.{1} ⥤ FGModuleCat.{0} ℚ) : Injective E where
  factors {X Y} g f _ := by
    have hm : Mono (f.app PUnit.unit) := inferInstance
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (f.app PUnit.unit).hom.hom
      (LinearMap.ker_eq_bot.2 (mono_inj _))
    refine ⟨⟨fun x => ObjectProperty.homMk (ModuleCat.ofHom r) ≫ g.app PUnit.unit, ?_⟩, ?_⟩
    · intro x y u
      cases x; cases y
      have hu : u = 𝟙 _ := Subsingleton.elim _ _
      subst hu
      simp
    · ext x v
      cases x
      have := LinearMap.congr_fun hr v
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      simp [this]

abbrev A := PUnit.{1} ⥤ FGModuleCat.{0} ℚ

noncomputable def E : A := (Functor.const _).obj (FGModuleCat.of ℚ ℚ)

lemma E_not_zero : ¬ IsZero E := by
  intro h
  have h1 : IsZero (E.obj PUnit.unit) := (Functor.isZero_iff E).1 h PUnit.unit
  have h2 : (𝟙 (E.obj PUnit.unit)) = 0 := h1.eq_of_src _ _
  have h3 := congrArg (fun f => f.hom.hom (1 : ℚ)) h2
  simp only [E] at h3
  have h4 : (1:ℚ) = 0 := h3
  exact one_ne_zero h4

abbrev c := ComplexShape.up ℤ

lemma rel : c.Rel 0 1 := by simp [c]

noncomputable abbrev J : HomologicalComplex A c := HomologicalComplex.double (𝟙 E) rel
noncomputable abbrev I : HomologicalComplex A c := (HomologicalComplex.single A c 1).obj E
noncomputable abbrev K : HomologicalComplex A c := (HomologicalComplex.single A c 0).obj E

noncomputable def i : I ⟶ J :=
  HomologicalComplex.mkHomFromSingle (HomologicalComplex.doubleXIso₁ (𝟙 E) rel (by decide)).inv
    (fun k _ => by
      rw [HomologicalComplex.double_d_eq_zero₀ _ _ 1 k (by decide), comp_zero])

noncomputable def p : J ⟶ K :=
  HomologicalComplex.mkHomToSingle (HomologicalComplex.doubleXIso₀ (𝟙 E) rel).hom
    (fun k _ => by
      rw [HomologicalComplex.double_d_eq_zero₁ _ _ k 0 (by decide), zero_comp])

lemma zI (n : ℤ) (h : n ≠ 1) : IsZero (I.X n) := HomologicalComplex.isZero_single_obj_X c 1 E n h
lemma zK (n : ℤ) (h : n ≠ 0) : IsZero (K.X n) := HomologicalComplex.isZero_single_obj_X c 0 E n h
lemma zJ (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) : IsZero (J.X n) :=
  HomologicalComplex.isZero_double_X _ _ n h0 h1

lemma ip : i ≫ p = 0 := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  by_cases h : n = 0
  · subst h; exact (zI 0 (by decide)).eq_of_src _ _
  · exact (zK n h).eq_of_tgt _ _

noncomputable abbrev S : ShortComplex (CochainComplex A ℤ) := ShortComplex.mk i p ip

lemma iso_i : IsIso (i.f 1) := by
  unfold i; rw [HomologicalComplex.mkHomFromSingle_f]; infer_instance

lemma iso_p : IsIso (p.f 0) := by
  unfold p; rw [HomologicalComplex.mkHomToSingle_f]; infer_instance

lemma Sexact : S.ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  by_cases h1 : n = 1
  · subst h1
    have hz : IsZero (K.X 1) := zK 1 (by decide)
    have := iso_i
    exact { exact := (ShortComplex.exact_iff_epi _ (hz.eq_of_tgt _ _)).2
              (show Epi (i.f 1) from inferInstance)
            mono_f := show Mono (i.f 1) from inferInstance
            epi_g := hz.epi _ }
  · by_cases h0 : n = 0
    · subst h0
      have hz : IsZero (I.X 0) := zI 0 (by decide)
      have := iso_p
      exact { exact := (ShortComplex.exact_iff_mono _ (hz.eq_of_src _ _)).2
                (show Mono (p.f 0) from inferInstance)
              mono_f := hz.mono _
              epi_g := show Epi (p.f 0) from inferInstance }
    · exact { exact := ShortComplex.exact_of_isZero_X₂ _ (zJ n h0 h1)
              mono_f := (zI n h1).mono _
              epi_g := (zK n h0).epi _ }

lemma nosplit : ¬ Nonempty S.Splitting := by
  rintro ⟨s⟩
  have h1 : i.f 1 ≫ s.r.f 1 = 𝟙 (I.X 1) := by
    have := congrArg (fun φ => φ.f 1) s.f_r
    simpa [S] using this
  have h2 : J.d 0 1 ≫ s.r.f 1 = s.r.f 0 ≫ I.d 0 1 := (s.r.comm 0 1).symm
  have h3 : s.r.f 0 = 0 := (zI 0 (by decide)).eq_of_tgt _ _
  rw [h3, zero_comp] at h2
  have hd : IsIso (J.d 0 1) := by
    unfold J; rw [HomologicalComplex.double_d _ _ (by decide)]; infer_instance
  have h4 : s.r.f 1 = 0 := by
    rw [← cancel_epi (J.d 0 1), h2, comp_zero]
  rw [h4, comp_zero] at h1
  have h5 : IsZero (I.X 1) := (IsZero.iff_id_eq_zero _).2 h1.symm
  exact E_not_zero (h5.of_iso (HomologicalComplex.singleObjXSelf c 1 E).symm)

end OMA.W262b

open OMA.W262b CategoryTheory CategoryTheory.Limits in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472677.main) := by
  intro h
  refine nosplit (h PUnit.{1} ℚ S Sexact ⟨1, 1, ?_⟩ ⟨0, 1, ?_⟩ ⟨0, 0, ?_⟩
    (fun n => inj _) (fun n => inj _) (fun n => inj _))
  · intro n hn; exact zI n (by omega)
  · intro n hn; exact zJ n (by omega) (by omega)
  · intro n hn; exact zK n (by omega)
