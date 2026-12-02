import OMAStatements.S_mo_123694
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_123694
open scoped BigOperators

namespace OMA

lemma vanishingMom {K E ι : Type} [Field K] [Field E] [DecidableEq ι]
    (V : ValuationSubring K) (q : V →+* E) (b : ι → K) (w : ι → K)
    (s : Finset ι)
    (hb : ∀ i ∈ s, ∃ t : V, (t : K) = (b i)⁻¹ ∧ q t = 0)
    (hn : ∀ i ∈ s, b i ≠ 0)
    (hm : ∀ k : ℕ, (∑ i ∈ s, w i * b i ^ k) ∈ V) (k : ℕ) :
    q ⟨∑ i ∈ s, w i * b i ^ k, hm k⟩ = 0 := by
  induction s using Finset.induction_on generalizing w with
  | empty => rw [← map_zero q]; congr 1
  | @insert a s ha ih =>
    obtain ⟨t, ht, ht0⟩ := hb a (Finset.mem_insert_self a s)
    let w' : ι → K := fun i => w i * (1 - t.val * b i)
    have hh (j : ℕ) : (∑ i ∈ s, w' i * b i ^ j) =
        (∑ i ∈ insert a s, w i * b i ^ j) - t.val * (∑ i ∈ insert a s, w i * b i ^ (j + 1)) := by
      have hzero : w' a = 0 := by
        dsimp [w']
        rw [ht, inv_mul_cancel₀ (hn a (Finset.mem_insert_self a s)), sub_self, mul_zero]
      calc
        _ = ∑ i ∈ insert a s, w' i * b i ^ j := by rw [Finset.sum_insert ha, hzero, zero_mul, zero_add]
        _ = _ := by
          simp only [w', Finset.mul_sum, ← Finset.sum_sub_distrib, pow_succ]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    have hm' (j : ℕ) : (∑ i ∈ s, w' i * b i ^ j) ∈ V := by
      rw [hh]
      exact sub_mem (hm j) (mul_mem t.property (hm (j + 1)))
    have he : (⟨∑ i ∈ s, w' i * b i ^ k, hm' k⟩ : V) =
        ⟨∑ i ∈ insert a s, w i * b i ^ k, hm k⟩ - t * ⟨∑ i ∈ insert a s, w i * b i ^ (k + 1), hm (k + 1)⟩ :=
      Subtype.ext (hh k)
    have hh' := ih w' (fun i hi => hb i (Finset.mem_insert_of_mem hi))
      (fun i hi => hn i (Finset.mem_insert_of_mem hi)) hm'
    simpa [he, ht0] using hh'

lemma nonIntegralInv {K : Type} [Field K] (V : ValuationSubring K) {b : K} (h : b ∉ V) :
    ∃ t : V, (t : K) = b⁻¹ ∧ IsLocalRing.residue V t = 0 := by
  have hmem : b⁻¹ ∈ V := (V.mem_or_inv_mem b).resolve_left h
  have hn : b ≠ 0 := fun e => h (e ▸ V.zero_mem)
  refine ⟨⟨b⁻¹, hmem⟩, rfl, ?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change ¬ IsUnit (⟨b⁻¹, hmem⟩ : V)
  intro hu
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hu
  have hh : b⁻¹ * c.val = 1 := congrArg Subtype.val hc
  have : c.val = b := by field_simp at hh; linear_combination hh
  exact h (this ▸ c.property)

lemma avoidFinite {K ι : Type} [Field K] [Algebra ℂ K] [DecidableEq ι]
    (V : ValuationSubring K) (hV : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    {b d : ι → K} (s : Finset ι) (h : ∀ i ∈ s, b i ∉ V ∨ d i ∉ V) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i ∈ s, b i + algebraMap ℂ K c * d i ∉ V := by
  classical
  have H (i : ι) (hi : i ∈ s) : ( {c : ℂ | b i + algebraMap ℂ K c * d i ∈ V} : Set ℂ).Subsingleton := by
    intro x hx y hy
    by_contra hne
    have e : (algebraMap ℂ K (x - y)) * d i ∈ V := by
      have eq : algebraMap ℂ K (x - y) * d i =
          (b i + algebraMap ℂ K x * d i) - (b i + algebraMap ℂ K y * d i) := by simp only [map_sub]; ring
      rw [eq]
      exact sub_mem hx hy
    have hd : d i ∈ V := by
      have ht := mul_mem (hV (x - y)⁻¹) e
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one, one_mul] at ht
    have hb := sub_mem hx (mul_mem (hV x) hd)
    change b i + algebraMap ℂ K x * d i - algebraMap ℂ K x * d i ∈ V at hb
    rw [add_sub_cancel_right] at hb
    exact (h i hi).elim (fun hb' => hb' hb) (fun hd' => hd' hd)
  let S : Set ℂ := {0} ∪ ⋃ i ∈ s, {c | b i + algebraMap ℂ K c * d i ∈ V}
  have hS : S.Finite := (Set.finite_singleton _).union (s.finite_toSet.biUnion fun i hi => (H i hi).finite)
  obtain ⟨c, hc⟩ := hS.exists_notMem
  refine ⟨c, fun hc0 => hc (Or.inl hc0), ?_⟩
  intro i hi hmem
  exact hc (Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, hmem⟩))

lemma existsPole {B K ι : Type} [CommRing B] [Algebra ℂ B] [Field K] [Algebra ℂ K]
    [DecidableEq ι] (V : ValuationSubring K) (hV : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    (f : ι → B →ₐ[ℂ] K) (s : Finset ι) (hs : ∀ i ∈ s, ∃ a, f i a ∉ V) :
    ∃ a, ∀ i ∈ s, f i a ∉ V := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨b, hb⟩ := hs i (Finset.mem_insert_self i s)
    obtain ⟨a, ha⟩ := ih (fun j h => hs j (Finset.mem_insert_of_mem h))
    obtain ⟨c, _, hc⟩ := avoidFinite V hV (b := fun j => f j a) (d := fun j => f j b)
      (insert i s) (fun j h => (Finset.mem_insert.mp h).elim (fun e => Or.inr (e ▸ hb)) (fun e => Or.inl (ha j e)))
    exact ⟨a + algebraMap ℂ B c * b, fun j hj => by simpa using hc j hj⟩

lemma killBad {B K ι : Type} [CommRing B] [Algebra ℂ B] [Field K] [Algebra ℂ K]
    [DecidableEq ι] (V : ValuationSubring K) (hV : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    (f : ι → B →ₐ[ℂ] K) (w : ι → K) (s : Finset ι)
    (hs : ∀ i ∈ s, ∃ a, f i a ∉ V) (h : ∀ a, (∑ i ∈ s, w i * f i a) ∈ V) (a : B) :
    IsLocalRing.residue V ⟨∑ i ∈ s, w i * f i a, h a⟩ = 0 := by
  obtain ⟨b, hb⟩ := existsPole V hV f s hs
  obtain ⟨c, _, hc⟩ := avoidFinite V hV (b := fun i => f i a) (d := fun i => f i b) s
    (fun i hi => Or.inr (hb i hi))
  have first (d : B) (hd : ∀ i ∈ s, f i d ∉ V) :
      IsLocalRing.residue V ⟨∑ i ∈ s, w i * f i d, h d⟩ = 0 := by
    have H (j : ℕ) : (∑ i ∈ s, w i * (f i d) ^ j) ∈ V := by simpa only [map_pow] using h (d ^ j)
    simpa only [pow_one] using vanishingMom V (IsLocalRing.residue V) (fun i => f i d) w s
      (fun i hi => nonIntegralInv V (hd i hi)) (fun i hi e => hd i hi (e.symm ▸ V.zero_mem)) H 1
  have done := first (a + algebraMap ℂ B c * b) (fun i hi => by simpa using hc i hi)
  have eq : (⟨∑ i ∈ s, w i * f i (a + algebraMap ℂ B c * b), h _⟩ : V) =
      ⟨∑ i ∈ s, w i * f i a,h a⟩ + ⟨algebraMap ℂ K c,hV c⟩ * ⟨∑ i ∈ s, w i * f i b,h b⟩ := by
    apply Subtype.ext
    simp only [map_add, map_mul, AlgHom.commutes, AddMemClass.coe_add, MulMemClass.coe_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rwa [eq, map_add, map_mul, first b hb, mul_zero, add_zero] at done

lemma complexPointOfFiniteType (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [Nontrivial R] : Nonempty (R →ₐ[ℂ] ℂ) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  let := finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ m)
  exact ⟨(IsAlgClosed.lift : (R ⧸ m) →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ m)⟩

lemma finiteSpecialization {B E ι : Type} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    [Field E] [Algebra ℂ E] [Fintype ι]
    (g : ι → B →ₐ[ℂ] E) (w : ι → ℤ) (v : B → ℂ)
    (hv : ∀ a, (∑ i, (w i : E) * g i a) = algebraMap ℂ E (v a)) :
    ∃ g' : ι → B →ₐ[ℂ] ℂ, ∀ a, (∑ i, (w i : ℂ) * g' i a) = v a := by
  classical
  let S : Subalgebra ℂ E := ⨆ i, (g i).range
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType ℂ B).out
  let t : Finset E := Finset.univ.biUnion fun i : ι => s.image (g i)
  have hfg : S.FG := by
    refine ⟨t, le_antisymm (Algebra.adjoin_le ?_) ?_⟩
    · intro x hx
      obtain ⟨i, _, hix⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hix
      exact (le_iSup (fun j => (g j).range) i) ⟨a, rfl⟩
    · apply iSup_le
      intro i
      calc
        (g i).range = (Algebra.adjoin ℂ (↑s : Set B)).map (g i) := by rw [hs]; simp
        _ = _ := Algebra.adjoin_image _ _ _ |>.symm
        _ ≤ Algebra.adjoin ℂ (↑t : Set E) := by
          apply Algebra.adjoin_mono
          rintro _ ⟨a, ha, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ ha⟩
  have : Algebra.FiniteType ℂ S := (Subalgebra.fg_iff_finiteType S).mp hfg
  let G (i : ι) : B →ₐ[ℂ] S := (Subalgebra.inclusion (le_iSup (fun i => (g i).range) i)).comp (g i).rangeRestrict
  obtain ⟨e⟩ := complexPointOfFiniteType S
  refine ⟨fun i => e.comp (G i), fun a => ?_⟩
  have h : (∑ i, (w i : S) * G i a) = algebraMap ℂ S (v a) := by
    apply Subtype.ext
    change (S.val : S →ₐ[ℂ] E) (∑ i, (w i : S) * G i a) = S.val (algebraMap ℂ S (v a))
    simpa [G, map_sum] using hv a
  simpa [map_sum] using congrArg e h

lemma toCommonField {P R : Type} [CommRing P] [Algebra ℂ P] [CommRing R] [Algebra ℂ R]
    (f : P →ₐ[ℂ] R) (v : P →ₐ[ℂ] ℂ) (h : RingHom.ker f ≤ RingHom.ker v) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (g : R →ₐ[ℂ] K) (V : ValuationSubring K)
      (hV : ∀ c : ℂ, algebraMap ℂ K c ∈ V),
      ∃ hmem : ∀ a, g (f a) ∈ V, ∀ a,
        IsLocalRing.residue V (⟨g (f a), hmem a⟩ : V) =
          IsLocalRing.residue V (⟨algebraMap ℂ K (v a), hV _⟩ : V) := by
  let : (RingHom.ker v).IsPrime := RingHom.ker_isPrime v
  let M : Submonoid R := (RingHom.ker v).primeCompl.map f.toMonoidHom
  have hM : (0 : R) ∉ M := by
    intro hh
    obtain ⟨p, hp, he⟩ := Submonoid.mem_map.mp hh
    exact hp (h he)
  have : Nontrivial (Localization M) := OreLocalization.nontrivial_iff.mpr hM
  obtain ⟨p, hp⟩ := Ideal.exists_maximal (Localization M)
  let K := Localization M ⧸ p
  let : Field K := Ideal.Quotient.field p
  let g : R →ₐ[ℂ] K := (Ideal.Quotient.mkₐ ℂ p).comp (IsScalarTower.toAlgHom ℂ R (Localization M))
  let k := g.comp f
  have hker : RingHom.ker k.rangeRestrict ≤ RingHom.ker v := by
    intro a ha
    by_contra hn
    have hu : IsUnit ((algebraMap R (Localization M)) (f a)) :=
      IsLocalization.map_units (Localization M) (⟨f a, Submonoid.mem_map.mpr ⟨a, hn, rfl⟩⟩ : M)
    have hu' := hu.map (Ideal.Quotient.mk p)
    change IsUnit (k a) at hu'
    have ha' : k a = 0 := congrArg Subtype.val (RingHom.mem_ker.mp ha)
    exact not_isUnit_zero (ha' ▸ hu')
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := k.rangeRestrict) k.rangeRestrict_surjective
  let ev0 : (P ⧸ RingHom.ker k.rangeRestrict) →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ _ v (fun _ ha => hker ha)
  let ev : k.range →ₐ[ℂ] ℂ := ev0.comp e.symm.toAlgHom
  have ev_apply (a : P) : ev ⟨k a, ⟨a, rfl⟩⟩ = v a := by
    change ev0 (e.symm (k.rangeRestrict a)) = v a
    have he : e ((Ideal.Quotient.mkₐ ℂ (RingHom.ker k.rangeRestrict)) a) = k.rangeRestrict a := by simp [e]
    rw [← he, AlgEquiv.symm_apply_apply]
    rfl
  let S : Subring K := k.range.toSubring
  let J : Ideal S := RingHom.ker ev
  obtain ⟨V, hV, hvJ⟩ := Ideal.image_subset_nonunits_valuationSubring J (RingHom.ker_ne_top ev)
  have hc (c : ℂ) : algebraMap ℂ K c ∈ V := hV (k.range.algebraMap_mem c)
  have hmem (a : P) : g (f a) ∈ V := hV ⟨a, rfl⟩
  refine ⟨K, inferInstance, inferInstance, g, V, hc, hmem, fun a => ?_⟩
  have hh : (⟨k a - algebraMap ℂ K (v a), sub_mem ⟨a, rfl⟩ (k.range.algebraMap_mem _)⟩ : S) ∈ J := by
    change ev ((⟨k a, ⟨a, rfl⟩⟩ : k.range) - algebraMap ℂ k.range (v a)) = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero, ev_apply]
  have hh' := hvJ (Set.mem_image_of_mem S.subtype hh)
  have he := (V.coe_mem_nonunits_iff (a := (⟨k a, hmem a⟩ : V) - (⟨_, hc (v a)⟩ : V))).mp (by exact hh')
  have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
  change IsLocalRing.residue V ((⟨g (f a), hmem a⟩ : V) - ⟨_, hc (v a)⟩) = 0 at h0
  rwa [map_sub, sub_eq_zero] at h0

lemma reducedMom {B K ι : Type} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    [Field K] [Algebra ℂ K] [Fintype ι] (V : ValuationSubring K) (hV : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    (f : ι → B →ₐ[ℂ] K) (w : ι → ℤ) (v : B → ℂ)
    (hmem : ∀ a, (∑ i, (w i : K) * f i a) ∈ V)
    (h : ∀ a, IsLocalRing.residue V ⟨∑ i, (w i : K) * f i a,hmem a⟩ =
      IsLocalRing.residue V ⟨algebraMap ℂ K (v a), hV _⟩) :
    ∃ (J : Type) (_ : Fintype J) (u : J → ℤ) (g : J → B →ₐ[ℂ] ℂ),
      ∀ a, (∑ i, (u i : ℂ) * g i a) = v a := by
  classical
  let good : Finset ι := Finset.univ.filter (fun i => ∀ a, f i a ∈ V)
  let bad : Finset ι := Finset.univ \ good
  have hgood (i : good) (a : B) : f i a ∈ V := (Finset.mem_filter.mp i.property).2 a
  let rk : ℂ →+* V := (algebraMap ℂ K).codRestrict V.toSubring hV
  let : Algebra ℂ (IsLocalRing.ResidueField V) := ((IsLocalRing.residue V).comp rk).toAlgebra
  let g (i : good) : B →ₐ[ℂ] IsLocalRing.ResidueField V :=
    { toRingHom := (IsLocalRing.residue V).comp ((f i).toRingHom.codRestrict V.toSubring (hgood i))
      commutes' c := by
        change IsLocalRing.residue V ⟨f i (algebraMap ℂ B c), _⟩ =
          IsLocalRing.residue V ⟨algebraMap ℂ K c, _⟩
        congr 1
        exact Subtype.ext ((f i).commutes c) }
  have hEq (a : B) : (∑ i ∈ bad, (w i : K) * f i a) +
        (∑ i : good, (w i : K) * f i a) = ∑ i, (w i : K) * f i a := by
    change (∑ i ∈ bad, (w i : K) * f i a) + (∑ i ∈ good.attach, (w i : K) * f i a) = _
    rw [Finset.sum_attach good (fun i => (w i : K) * f i a), Finset.sum_sdiff (Finset.subset_univ good)]
  have hGoodMem (a : B) : (∑ i : good, (w i : K) * f i a) ∈ V :=
    sum_mem fun i _ => mul_mem (by simpa only [map_intCast] using hV (w i : ℂ)) (hgood i a)
  have hBadMem (a : B) : (∑ i ∈ bad, (w i : K) * f i a) ∈ V := by
    rw [← add_sub_cancel_right (∑ i ∈ bad, (w i : K) * f i a) (∑ i : good, (w i : K) * f i a), hEq]
    exact sub_mem (hmem a) (hGoodMem a)
  have hBadZero (a : B) := killBad V hV f (fun i => (w i : K)) bad (by
    intro i hi
    simpa [bad, good] using hi) hBadMem a
  have hRed (a : B) : (∑ i : good, (w i : IsLocalRing.ResidueField V) * g i a) =
      algebraMap ℂ (IsLocalRing.ResidueField V) (v a) := by
    have he : (⟨∑ i, (w i : K) * f i a, hmem a⟩ : V) =
        ⟨∑ i ∈ bad, (w i : K) * f i a, hBadMem a⟩ +
        ∑ i : good, (w i : V) * (⟨f i a, hgood i a⟩ : V) := by
      apply Subtype.ext
      change _ = (∑ i ∈ bad, (w i : K) * f i a) +
        V.toSubring.subtype (∑ i : good, (w i : V) * (⟨f i a, hgood i a⟩ : V))
      simpa [map_sum] using (hEq a).symm
    have hh := h a
    rw [he, map_add, hBadZero, zero_add, map_sum] at hh
    change (∑ i : good, (w i : IsLocalRing.ResidueField V) * IsLocalRing.residue V ⟨f i a, hgood i a⟩) =
      IsLocalRing.residue V ⟨algebraMap ℂ K (v a), hV _⟩
    simpa only [map_mul, map_intCast] using hh
  obtain ⟨f', hf'⟩ := finiteSpecialization g (fun i => w i) v hRed
  exact ⟨good, inferInstance, fun i => w i, f', hf'⟩

noncomputable def cStructure (X : ComplexScheme) : ℂ →+* Γ(X.left, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.hom.appTop).hom

noncomputable def cSections (X : ComplexScheme) : CommAlgCat ℂ :=
  @CommAlgCat.of ℂ _ Γ(X.left, ⊤) _ (cStructure X).toAlgebra

noncomputable def cSectionsMap {X Y : ComplexScheme} (f : X ⟶ Y) : cSections Y ⟶ cSections X :=
  CommAlgCat.ofHom (X := cSections Y) (Y := cSections X) {
    toRingHom := f.left.appTop.hom
    commutes' c := by
      change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ Y.hom.appTop ≫ f.left.appTop) c =
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.hom.appTop) c
      erw [← Scheme.Hom.comp_appTop, Over.w] }

noncomputable abbrev cSpec (R : CommAlgCat ℂ) : ComplexScheme :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))

noncomputable def sectionRingHom {X : ComplexScheme} {R : CommAlgCat ℂ}
    (f : R ⟶ cSections X) : CommRingCat.of R ⟶ Γ(X.left, ⊤) :=
  CommRingCat.ofHom f.hom.toRingHom

lemma structToSpec (X : ComplexScheme) :
    X.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (cStructure X)) = X.hom := by
  change X.left.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.hom.appTop) = X.hom
  erw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
  have h : (Spec (CommRingCat.of ℂ)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv = 𝟙 _ := by simp
  erw [← Category.assoc, Category.assoc X.hom, h, Category.comp_id]

noncomputable def toCSpec {X : ComplexScheme} {R : CommAlgCat ℂ}
    (f : R ⟶ cSections X) : X ⟶ cSpec R :=
  Over.homMk (X.left.toSpecΓ ≫ Spec.map (sectionRingHom f)) (by
    change (_ ≫ _) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = X.hom
    erw [Category.assoc, ← Spec.map_comp]
    have H : CommRingCat.ofHom (algebraMap ℂ R) ≫ sectionRingHom f =
        CommRingCat.ofHom (cStructure X) := by ext x; exact f.hom.commutes x
    erw [H, structToSpec])

noncomputable def pointValue (X : ComplexScheme) (p : ComplexPoints X) : cSections X →ₐ[ℂ] ℂ :=
  { toRingHom := (p.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
    commutes' c := by
      change (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.hom.appTop) ≫ p.left.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) c = c
      erw [Category.assoc, ← Scheme.Hom.comp_appTop_assoc, Over.w]
      change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ 𝟙 _ ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) c = c
      simp }

lemma toSpecBase : (Spec (CommRingCat.of ℂ)).toSpecΓ =
    Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom := by
  apply (cancel_mono (Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv)).mp
  rw [← Spec.map_comp]
  simp

set_option maxHeartbeats 1000000 in
lemma imageOfLift {X : ComplexScheme} {R : CommAlgCat ℂ} (f : R ⟶ cSections X) (p : ComplexPoints X) :
    (p ≫ toCSpec f).left = Spec.map (CommRingCat.ofHom ((pointValue X p).comp f.hom).toRingHom) := by
  change p.left ≫ (_ ≫ Spec.map (sectionRingHom f)) = _
  erw [Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp]
  change (Spec (CommRingCat.of ℂ)).toSpecΓ ≫ _ = _
  erw [toSpecBase, ← Spec.map_comp]
  congr 1

lemma pointValue_comp {X Y : ComplexScheme} (p : ComplexPoints X) (f : X ⟶ Y) :
    pointValue Y (p ≫ f) = (pointValue X p).comp (cSectionsMap f).hom := by
  ext a
  change (((p.left ≫ f.left).appTop) ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) a = _
  rw [Scheme.Hom.comp_appTop]
  rfl

lemma specMap_inj {R S : CommRingCat.{0}} {f g : R ⟶ S} (h : Spec.map f = Spec.map g) : f = g :=
  Quiver.Hom.op_inj (Scheme.Spec.map_injective (a₁ := f.op) (a₂ := g.op) h)

lemma pointValue_bijective (X : ComplexScheme) [IsAffine X.left] :
    Function.Bijective (pointValue X) := by
  let L (p : ComplexPoints X) := p.left ≫ X.left.toSpecΓ
  let V (v : cSections X →ₐ[ℂ] ℂ) : Γ(X.left, ⊤) ⟶ CommRingCat.of ℂ := CommRingCat.ofHom v.toRingHom
  have hL (p : ComplexPoints X) : L p = Spec.map (V (pointValue X p)) := by
    change p.left ≫ X.left.toSpecΓ = _
    erw [Scheme.toSpecΓ_naturality, toSpecBase, ← Spec.map_comp]
    rfl
  constructor
  · intro p q he
    apply Over.OverMorphism.ext
    apply (cancel_mono X.left.toSpecΓ).mp
    change L p = L q
    rw [hL, hL, he]
  · intro v
    have hStruct : CommRingCat.ofHom (cStructure X) ≫ V v = 𝟙 (CommRingCat.of ℂ) := by
      ext c
      exact v.commutes c
    let p : ComplexPoints X := Over.homMk (Spec.map (V v) ≫ X.left.isoSpec.inv) (by
      erw [← structToSpec X]
      change _ ≫ _ = 𝟙 (Spec (CommRingCat.of ℂ))
      erw [Category.assoc, Scheme.isoSpec_inv_toSpecΓ_assoc, ← Spec.map_comp, hStruct, Spec.map_id])
    refine ⟨p, ?_⟩
    have H : L p = Spec.map (V v) := by
      change (Spec.map (V v) ≫ X.left.isoSpec.inv) ≫ X.left.toSpecΓ = _
      simp
    rw [hL p] at H
    ext a
    exact congrArg (fun f : Γ(X.left, ⊤) ⟶ CommRingCat.of ℂ => f a) (specMap_inj H)

lemma cSections_finite (X : ComplexScheme) [IsAffine X.left] (h : LocallyOfFiniteType X.hom) :
    Algebra.FiniteType ℂ (cSections X) := by
  have : IsAffine complexSpec := isAffine_Spec _
  have h₁ : X.hom.appTop.hom.FiniteType := HasRingHomProperty.appTop @LocallyOfFiniteType X.hom h
  have h₂ : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).2)
  exact h₁.comp h₂

noncomputable def cSpecMap {R S : CommAlgCat ℂ} (f : R ⟶ S) : cSpec S ⟶ cSpec R :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.hom.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ S))
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact f.hom.commutes x)

lemma cSpecMap_comp {R S T : CommAlgCat ℂ} (f : R ⟶ S) (g : S ⟶ T) :
    cSpecMap (f ≫ g) = cSpecMap g ≫ cSpecMap f := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (f ≫ g).hom.toRingHom) =
    Spec.map (CommRingCat.ofHom g.hom.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.hom.toRingHom)
  rw [← Spec.map_comp]
  rfl

lemma cSpecMap_id (R : CommAlgCat ℂ) : cSpecMap (𝟙 R) = 𝟙 (cSpec R) := by
  apply Over.OverMorphism.ext
  exact Spec.map_id (CommRingCat.of R)

lemma cSpecMap_closed {R S : CommAlgCat ℂ} (f : R ⟶ S) (hf : Function.Surjective f.hom) :
    IsClosedImmersion (cSpecMap f).left := IsClosedImmersion.spec_of_surjective _ hf

lemma cSpecMap_mono {R S : CommAlgCat ℂ} (f : R ⟶ S) (hf : Function.Surjective f.hom) :
    Mono (cSpecMap f) := by
  have : IsClosedImmersion (cSpecMap f).left := cSpecMap_closed f hf
  refine Functor.mono_of_mono_map (Over.forget complexSpec) ?_
  change Mono (cSpecMap f).left
  infer_instance

noncomputable def cSpecEval {R : CommAlgCat ℂ} (p : ComplexPoints (cSpec R)) : R →ₐ[ℂ] ℂ := by
  let pp : Scheme.Spec.obj (Opposite.op (CommRingCat.of ℂ)) ⟶
      Scheme.Spec.obj (Opposite.op (CommRingCat.of R)) := p.left
  let f := (Scheme.Spec.preimage pp).unop
  have hf : Spec.map f = pp := Scheme.Spec.map_preimage pp
  refine { toRingHom := f.hom, commutes' c := ?_ }
  have hh : Spec.map f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = 𝟙 (Spec (CommRingCat.of ℂ)) := by
    rw [hf]
    exact Over.w p
  rw [← Spec.map_comp, ← Spec.map_id] at hh
  exact congrArg (fun g : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => g c) (specMap_inj hh)

lemma cSpecEval_spec {R : CommAlgCat ℂ} (p : ComplexPoints (cSpec R)) :
    Spec.map (CommRingCat.ofHom (cSpecEval p).toRingHom) = p.left :=
  Scheme.Spec.map_preimage (X := Opposite.op (CommRingCat.of ℂ)) (Y := Opposite.op (CommRingCat.of R)) p.left

lemma cSpecEval_inj {R : CommAlgCat ℂ} : Function.Injective (@cSpecEval R) := by
  intro p q h
  apply Over.OverMorphism.ext
  rw [← cSpecEval_spec p, ← cSpecEval_spec q, h]

lemma eval_eq_of_left {R : CommAlgCat ℂ} (p : ComplexPoints (cSpec R)) (v : R →ₐ[ℂ] ℂ)
    (h : p.left = Spec.map (CommRingCat.ofHom v.toRingHom)) : cSpecEval p = v := by
  have he := specMap_inj ((cSpecEval_spec p).trans h)
  ext a
  exact congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of ℂ => f a) he

lemma cSpecEval_comp {R S : CommAlgCat ℂ} (f : R ⟶ S) (p : ComplexPoints (cSpec S)) :
    cSpecEval (p ≫ cSpecMap f) = (cSpecEval p).comp f.hom := by
  apply eval_eq_of_left
  change p.left ≫ Spec.map (CommRingCat.ofHom f.hom.toRingHom) = _
  erw [← cSpecEval_spec p, ← Spec.map_comp] <;> rfl

lemma finite_inf_prime {A ι : Type} [CommRing A] (I : ι → Ideal A) (s : Finset ι)
    (p : Ideal A) [hp : p.IsPrime] (h : (⨅ i ∈ s, I i) ≤ p) : ∃ i ∈ s, I i ≤ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h; exact (hp.ne_top h).elim
  | @insert a s ha ih =>
    rw [Finset.iInf_insert] at h
    by_cases H : I a ≤ p
    · exact ⟨a, Finset.mem_insert_self a s, H⟩
    · obtain ⟨x, hx, hxp⟩ := Set.not_subset.mp H
      have h' : (⨅ i ∈ s, I i) ≤ p := fun y hy =>
        (hp.mem_or_mem (h ⟨(I a).mul_mem_right y hx, (⨅ i ∈ s, I i).mul_mem_left x hy⟩)).resolve_left hxp
      obtain ⟨i, hi, hh⟩ := ih h'
      exact ⟨i, Finset.mem_insert_of_mem hi, hh⟩

noncomputable abbrev momRing (X : ComplexScheme) := MvPolynomial (cSections X) ℂ

def momSign {n m : ℕ} : Fin n ⊕ Fin m → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

noncomputable def momTuple (X : ComplexScheme) (n m : ℕ) : momRing X →ₐ[ℂ] cSections (tupleScheme X n m) :=
  MvPolynomial.aeval (fun (a : cSections X) => ∑ i : Fin n ⊕ Fin m,
    (momSign i : cSections (tupleScheme X n m)) *
    (cSectionsMap (X := tupleScheme X n m) (Y := X) (Pi.π (fun _ : Fin n ⊕ Fin m => X) i)).hom a)

noncomputable def stageIdeal (X : ComplexScheme) (N : ℕ) : Ideal (momRing X) :=
  ⨅ i ∈ (Finset.range (N+1) ×ˢ Finset.range (N+1)), RingHom.ker (momTuple X i.1 i.2)

lemma stage_antitone (X : ComplexScheme) : Antitone (stageIdeal X) := by
  intro n m h
  apply le_iInf₂
  intro i hi
  apply iInf₂_le
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_product.mp hi).1; omega),
    Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_product.mp hi).2; omega)⟩

noncomputable abbrev stageRing (X : ComplexScheme) (N : ℕ) : CommAlgCat ℂ :=
  CommAlgCat.of ℂ (momRing X ⧸ stageIdeal X N)

noncomputable def stageStep (X : ComplexScheme) {n m : ℕ} (h : n ≤ m) : stageRing X m ⟶ stageRing X n :=
  CommAlgCat.ofHom (Ideal.Quotient.factorₐ ℂ (stage_antitone X h))

noncomputable def stageIncl (X : ComplexScheme) (n : ℕ) :
    CommAlgCat.of ℂ (momRing X) ⟶ stageRing X n :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ ℂ _)

noncomputable def stageDiagram (X : ComplexScheme) : ℕ ⥤ ComplexScheme where
  obj n := cSpec (stageRing X n)
  map f := cSpecMap (stageStep X (leOfHom f))
  map_id n := by
    change cSpecMap (stageStep X (leOfHom (𝟙 n))) = 𝟙 _
    rw [show stageStep X (leOfHom (𝟙 n)) = 𝟙 _ from by
      apply CommAlgCat.hom_ext
      exact Ideal.Quotient.factorₐ_refl _]
    apply cSpecMap_id
  map_comp f g := by
    change cSpecMap (stageStep X (leOfHom (f ≫ g))) = cSpecMap (stageStep X _) ≫ cSpecMap (stageStep X _)
    rw [← cSpecMap_comp]
    congr 1
    apply CommAlgCat.hom_ext
    exact (Ideal.Quotient.factorₐ_comp ℂ _ _).symm

noncomputable def stageNat (X : ComplexScheme) : stageDiagram X ⟶
    (Functor.const ℕ).obj (cSpec (CommAlgCat.of ℂ (momRing X))) where
  app n := cSpecMap (stageIncl X n)
  naturality := by
    intro i j f
    change cSpecMap (stageStep X (leOfHom f)) ≫ cSpecMap (stageIncl X j) =
      cSpecMap (stageIncl X i) ≫ 𝟙 _
    rw [← cSpecMap_comp, Category.comp_id]
    congr 1

lemma stageIdeal_le (X : ComplexScheme) (n m N : ℕ) (hn : n ≤ N) (hm : m ≤ N) :
    stageIdeal X N ≤ RingHom.ker (momTuple X n m) :=
  iInf₂_le (f := fun (i : ℕ × ℕ) (_ : i ∈ Finset.range (N+1) ×ˢ Finset.range (N+1)) =>
      RingHom.ker (momTuple X i.1 i.2)) (n,m)
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)

noncomputable def stageTuple (X : ComplexScheme) (n m N : ℕ) (hn : n ≤ N) (hm : m ≤ N) :
    stageRing X N ⟶ cSections (tupleScheme X n m) :=
  CommAlgCat.ofHom (X := stageRing X N) (Y := cSections (tupleScheme X n m)) <|
    Ideal.Quotient.liftₐ _ (momTuple X n m) (fun _ h => stageIdeal_le X n m N hn hm h)

lemma stageStep_surj (X : ComplexScheme) {n m : ℕ} (h : n ≤ m) :
    Function.Surjective (stageStep X h).hom := Ideal.Quotient.factor_surjective (stage_antitone X h)

lemma stageIncl_surj (X : ComplexScheme) (n : ℕ) :
    Function.Surjective (stageIncl X n).hom := Ideal.Quotient.mk_surjective

lemma stageTuple_comp (X : ComplexScheme) (n m N : ℕ) (hn : n ≤ N) (hm : m ≤ N) :
    (stageTuple X n m N hn hm).hom.comp (stageIncl X N).hom = momTuple X n m :=
    Ideal.Quotient.liftₐ_comp _ _ _

lemma exists_signed_words {α : Type} (u : FreeAbelianGroup α) :
    ∃ (a b : List α), (a.map FreeAbelianGroup.of).sum - (b.map FreeAbelianGroup.of).sum = u := by
  induction u using FreeAbelianGroup.induction_on with
  | zero => exact ⟨[], [], by simp⟩
  | of x => exact ⟨[x], [], by simp⟩
  | neg x => exact ⟨[], [x], by simp⟩
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    refine ⟨a ++ c, b ++ d, ?_⟩
    simp only [List.map_append, List.sum_append]
    abel

lemma exists_signed_sum (X : ComplexScheme) (u : FreeAbelianGroup (ComplexPoints X)) :
    ∃ n m p, signedSum X n m p = u := by
  obtain ⟨a, b, rfl⟩ := exists_signed_words u
  let f : Fin a.length ⊕ Fin b.length → ComplexPoints X := Sum.elim a.get b.get
  let p : ComplexPoints (tupleScheme X a.length b.length) := Pi.lift f
  have hπ (i : Fin a.length ⊕ Fin b.length) : p ≫ Pi.π (fun _ : Fin a.length ⊕ Fin b.length => X) i = f i := Pi.lift_π f i
  have hw (l : List (ComplexPoints X)) : (List.ofFn (fun i => FreeAbelianGroup.of (l.get i))) = l.map FreeAbelianGroup.of := by
    calc
      _ = (List.ofFn l.get).map FreeAbelianGroup.of := List.map_ofFn.symm
      _ = _ := by rw [List.ofFn_get]
  refine ⟨a.length, b.length, p, ?_⟩
  simp only [signedSum, hπ, f, Sum.elim_inl, Sum.elim_inr, ← Fin.sum_ofFn, hw]

noncomputable def momentEmbedding {B α : Type} [CommRing B] [Algebra ℂ B]
    (p : α → B →ₐ[ℂ] ℂ) : FreeAbelianGroup α →+ (B → ℂ) :=
  FreeAbelianGroup.lift (fun i => ⇑(p i))

lemma momentEmbedding_inj {B α : Type} [CommRing B] [Algebra ℂ B]
    (p : α → B →ₐ[ℂ] ℂ) (hp : Function.Injective p) :
    Function.Injective (momentEmbedding p) := by
  classical
  have H : LinearIndependent ℂ (fun i : α => (p i : B → ℂ)) :=
    (linearIndependent_monoidHom B ℂ).comp (fun i => (p i).toMonoidHom) (fun i j h => hp (AlgHom.ext fun x => DFunLike.congr_fun h x))
  let F : FreeAbelianGroup α ≃+ (α →₀ ℤ) := FreeAbelianGroup.equivFinsupp α
  let T : (α →₀ ℤ) →+ (α →₀ ℂ) := Finsupp.mapRange.addMonoidHom (Int.castAddHom ℂ)
  have ht : Function.Injective T := Finsupp.mapRange_injective (Int.castAddHom ℂ) (map_zero _) Int.cast_injective
  let L := Finsupp.linearCombination ℂ (fun i : α => (p i : B → ℂ))
  have hL : Function.Injective L := by
    intro x y h
    exact sub_eq_zero.mp (linearIndependent_iff.mp H (x-y) (by rw [map_sub, h, sub_self]))
  have h : momentEmbedding p = L.toAddMonoidHom.comp (T.comp F.toAddMonoidHom) := by
    apply FreeAbelianGroup.lift_ext
    intro i
    simp [F, T, L, momentEmbedding, Finsupp.linearCombination_single]
  rw [h]
  exact hL.comp (ht.comp F.injective)

lemma moment_tuple_eval (X : ComplexScheme) (n m : ℕ) (p : ComplexPoints (tupleScheme X n m)) (a : cSections X) :
    pointValue _ p (momTuple X n m (MvPolynomial.X a)) =
      momentEmbedding (pointValue X) (signedSum X n m p) a := by
  have hh (i : Fin n ⊕ Fin m) : (pointValue X (p ≫ Pi.π (fun _ : Fin n ⊕ Fin m => X) i)) a =
      (pointValue (tupleScheme X n m) p) ((cSectionsMap (X := tupleScheme X n m) (Y := X) (Pi.π (fun _ : Fin n ⊕ Fin m => X) i)).hom a) :=
    DFunLike.congr_fun (pointValue_comp (X := tupleScheme X n m) (Y := X) p (Pi.π (fun _ : Fin n ⊕ Fin m => X) i)) a
  simp [momTuple, Fintype.sum_sum_type, momSign, sub_eq_add_neg, map_sum, Finset.sum_neg_distrib,
      momentEmbedding, signedSum, Finset.sum_apply, hh]

set_option maxHeartbeats 1000000 in
lemma stagePoint_rep (X : ComplexScheme) [IsAffine X.left] [Algebra.FiniteType ℂ (cSections X)]
    (N : ℕ) (u : stageRing X N →ₐ[ℂ] ℂ) :
    ∃ z : FreeAbelianGroup (ComplexPoints X), ∀ a,
      momentEmbedding (pointValue X) z a = u ((stageIncl X N).hom (MvPolynomial.X a)) := by
  classical
  let v := u.comp (stageIncl X N).hom
  have hi : stageIdeal X N ≤ RingHom.ker v := by
    intro p hp
    change u (Ideal.Quotient.mk (stageIdeal X N) p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  have : (RingHom.ker v).IsPrime := RingHom.ker_isPrime v
  obtain ⟨⟨n,m⟩, _, hk⟩ := finite_inf_prime (fun (i : ℕ × ℕ) => RingHom.ker (momTuple X i.1 i.2))
    (Finset.range (N+1) ×ˢ Finset.range (N+1)) (RingHom.ker v) hi
  obtain ⟨K, _, _, g, V, hV, hmem, hv⟩ := toCommonField (momTuple X n m) v hk
  let f (i : Fin n ⊕ Fin m) : cSections X →ₐ[ℂ] K :=
    g.comp (cSectionsMap (X := tupleScheme X n m) (Y := X) (Pi.π (fun _ : Fin n ⊕ Fin m => X) i)).hom
  have hEq (a : cSections X) : (∑ i, (momSign i : K) * f i a) = g (momTuple X n m (MvPolynomial.X a)) := by
    simp only [momTuple, MvPolynomial.aeval_X, map_sum, map_mul, map_intCast, f, AlgHom.comp_apply]
  have hmem' (a : cSections X) : (∑ i, (momSign i : K) * f i a) ∈ V := hEq a ▸ hmem (MvPolynomial.X a)
  have hv' (a : cSections X) : IsLocalRing.residue V ⟨∑ i, (momSign i : K) * f i a, hmem' a⟩ =
      IsLocalRing.residue V ⟨algebraMap ℂ K (v (MvPolynomial.X a)), hV _⟩ := by
    have he : (⟨∑ i, (momSign i : K) * f i a, hmem' a⟩ : V) = ⟨_, hmem (MvPolynomial.X a)⟩ := Subtype.ext (hEq a)
    rw [he]
    exact hv (MvPolynomial.X a)
  obtain ⟨J, _, w, k, h⟩ := reducedMom V hV f momSign (fun a => v (MvPolynomial.X a)) hmem' hv'
  choose p hp using fun j : J => (pointValue_bijective X).2 (k j)
  refine ⟨∑ j, w j • FreeAbelianGroup.of (p j), fun a => ?_⟩
  simpa [momentEmbedding, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, hp, v] using h a

lemma colimAmbient {C : Type 1} [Category.{0} C] (D : ℕ ⥤ C)
    (Y : C) (t : D ⟶ (Functor.const ℕ).obj Y) [∀ i, Mono (t.app i)] (Z : C) :
    ∃ F : (colimit (D ⋙ yoneda)).obj (Opposite.op Z) → (Z ⟶ Y), Function.Injective F ∧
      ∀ (i : ℕ) (p : Z ⟶ D.obj i), F ((colimit.ι (D ⋙ yoneda) i).app (Opposite.op Z) p) = p ≫ t.app i := by
  let L := D ⋙ yoneda
  let c : Cocone L :=
    { pt := yoneda.obj Y
      ι := { app := fun i => yoneda.map (t.app i)
             naturality := by
               intro i j f
               change yoneda.map (D.map f) ≫ yoneda.map (t.app j) = yoneda.map (t.app i) ≫ 𝟙 _
               rw [← yoneda.map_comp, Category.comp_id]
               congr 1
               simpa using t.naturality f } }
  let F := (colimit.desc L c).app (Opposite.op Z)
  have he (i : ℕ) (p : Z ⟶ D.obj i) : F ((colimit.ι L i).app (Opposite.op Z) p) = p ≫ t.app i :=
    congrArg (fun f : L.obj i ⟶ yoneda.obj Y => f.app (Opposite.op Z) p) (colimit.ι_desc c i)
  refine ⟨F, ?_, he⟩
  intro a b hab
  obtain ⟨i, p, rfl⟩ := FunctorToTypes.jointly_surjective' L (Opposite.op Z) a
  obtain ⟨j, q, rfl⟩ := FunctorToTypes.jointly_surjective' L (Opposite.op Z) b
  change F ((colimit.ι L i).app (Opposite.op Z) p) = F ((colimit.ι L j).app (Opposite.op Z) q) at hab
  rw [he, he] at hab
  let f : i ⟶ max i j := homOfLE (le_max_left ..)
  let g : j ⟶ max i j := homOfLE (le_max_right ..)
  have e₁ : D.map f ≫ t.app (max i j) = t.app i := by simpa using t.naturality f
  have e₂ : D.map g ≫ t.app (max i j) = t.app j := by simpa using t.naturality g
  have h : p ≫ D.map f = q ≫ D.map g := (cancel_mono (t.app (max i j))).mp (by simpa only [Category.assoc, e₁, e₂] using hab)
  have hι (i k : ℕ) (f : i ⟶ k) (p : Z ⟶ D.obj i) :
      (colimit.ι L k).app (Opposite.op Z) (p ≫ D.map f) = (colimit.ι L i).app (Opposite.op Z) p :=
    congrArg (fun f' : L.obj i ⟶ colimit L => f'.app (Opposite.op Z) p) (colimit.w L f)
  change (colimit.ι L i).app (Opposite.op Z) p = (colimit.ι L j).app (Opposite.op Z) q
  rw [← hι i _ f p, ← hι j _ g q, h]

end OMA

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_123694.main := by
  intro X ha hf _
  classical
  have : Algebra.FiniteType ℂ (cSections X) := cSections_finite X hf
  let D := stageDiagram X
  let L := D ⋙ yoneda
  let A := colimit L
  have (i : ℕ) : Mono ((stageNat X).app i) := cSpecMap_mono (stageIncl X i) (stageIncl_surj X i)
  obtain ⟨F, hF, Fstage⟩ := colimAmbient D _ (stageNat X) complexPoint
  let v (u : A.obj (Opposite.op complexPoint)) (a : cSections X) : ℂ := cSpecEval (F u) (MvPolynomial.X a)
  have hv_inj : Function.Injective v := by
    intro a b h
    apply hF
    apply cSpecEval_inj
    apply MvPolynomial.algHom_ext
    intro j
    exact congrFun h j
  let M := momentEmbedding (pointValue X)
  have hM : Function.Injective M := momentEmbedding_inj _ (pointValue_bijective X).1
  have stageValue (i : ℕ) (p : ComplexPoints (D.obj i)) :
      cSpecEval (F ((colimit.ι L i).app (Opposite.op complexPoint) p)) =
        (cSpecEval p).comp (stageIncl X i).hom := by
    rw [Fstage i p]
    exact cSpecEval_comp (stageIncl X i) p
  let lt (n m : ℕ) : tupleScheme X n m ⟶ D.obj (max n m) :=
    toCSpec (stageTuple X n m (max n m) (le_max_left ..) (le_max_right ..))
  have liftVal (n m : ℕ) (p : ComplexPoints (tupleScheme X n m)) :
      v ((colimit.ι L (max n m)).app (Opposite.op complexPoint) (p ≫ lt n m)) = M (signedSum X n m p) := by
    funext a
    change cSpecEval (F ((colimit.ι L _).app _ (p ≫ lt n m))) (MvPolynomial.X a) = _
    rw [stageValue]
    let t := stageTuple X n m (max n m) (le_max_left ..) (le_max_right ..)
    have H : cSpecEval (p ≫ lt n m) = (pointValue _ p).comp t.hom :=
      eval_eq_of_left _ _ (imageOfLift t p)
    refine (DFunLike.congr_fun H ((stageIncl X (max n m)).hom (MvPolynomial.X a))).trans ?_
    change pointValue _ p (t.hom ((stageIncl X (max n m)).hom (MvPolynomial.X a))) = _
    erw [show t.hom ((stageIncl X (max n m)).hom (MvPolynomial.X a)) = momTuple X n m (MvPolynomial.X a) from
      DFunLike.congr_fun (stageTuple_comp X n m (max n m) (le_max_left ..) (le_max_right ..)) _]
    exact moment_tuple_eval X n m p a
  have hR (u : A.obj (Opposite.op complexPoint)) : ∃ z, M z = v u := by
    obtain ⟨i, p, rfl⟩ := FunctorToTypes.jointly_surjective' L (Opposite.op complexPoint) u
    obtain ⟨z, hz⟩ := stagePoint_rep X i (cSpecEval p)
    refine ⟨z, ?_⟩
    funext a
    change M z a = cSpecEval (F ((colimit.ι L i).app _ p)) (MvPolynomial.X a)
    rw [stageValue]
    exact hz a
  let e (u : A.obj (Opposite.op complexPoint)) := (hR u).choose
  have he (u : A.obj (Opposite.op complexPoint)) : M (e u) = v u := (hR u).choose_spec
  have hb : Function.Bijective e := by
    constructor
    · intro a b h
      apply hv_inj
      rw [← he, ← he, h]
    · intro z
      obtain ⟨n,m,p,rfl⟩ := exists_signed_sum X z
      refine ⟨(colimit.ι L (max n m)).app (Opposite.op complexPoint) (p ≫ lt n m), hM ?_⟩
      rw [he, liftVal]
  refine ⟨A, Equiv.ofBijective e hb, ⟨IndObjectPresentation.ofCocone (colimit.cocone L) (colimit.isColimit L), ?_⟩, ?_⟩
  · intro i j f
    change IsClosedImmersion (cSpecMap (stageStep X (leOfHom f))).left
    exact cSpecMap_closed _ (stageStep_surj X _)
  · intro n m
    refine ⟨yoneda.map (lt n m) ≫ colimit.ι L (max n m), fun p => ?_⟩
    change e ((colimit.ι L (max n m)).app _ (p ≫ lt n m)) = _
    apply hM
    rw [he, liftVal]
