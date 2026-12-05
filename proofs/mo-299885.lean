import OMAStatements.S_mo_299885

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_299885

universe u v
namespace ProjectiveCounter

variable (R : Type u) [CommRing R]

abbrev gr := MvPolynomial.homogeneousSubmodule (Fin 2) R
noncomputable instance : GradedAlgebra (gr R) := MvPolynomial.gradedAlgebra
noncomputable abbrev x (i : Fin 2) : MvPolynomial (Fin 2) R := MvPolynomial.X i
lemma x_mem (i : Fin 2) : x R i ∈ gr R 1 := MvPolynomial.isHomogeneous_X R i
noncomputable abbrev A := HomogeneousLocalization.Away (gr R) (x R 0)
noncomputable abbrev L := Localization.Away (x R 0)
noncomputable def frac (n : ℕ) (p : MvPolynomial (Fin 2) R) (hp : p ∈ gr R n) : A R :=
  HomogeneousLocalization.Away.mk (gr R) (x_mem R 0) n p (by simpa using hp)
noncomputable def j : Spec (CommRingCat.of (A R)) ⟶ Proj (gr R) :=
  Proj.awayι (gr R) _ (x_mem R 0) (by omega)
instance : IsOpenImmersion (j R) := by
  unfold j
  exact Proj.instIsOpenImmersionAwayι _ _ _ _

variable {R} {B : Type v} [CommRing B]

def ev (c : R →+* B) (b : B) : MvPolynomial (Fin 2) R →+* B :=
  MvPolynomial.eval₂Hom c (fun i => if i = 0 then 1 else b)

lemma ev_x0 (c : R →+* B) (b : B) : ev c b (x R 0) = 1 := by simp [ev]
lemma ev_x1 (c : R →+* B) (b : B) : ev c b (x R 1) = b := by simp [ev]
noncomputable def lev (c : R →+* B) (b : B) : L R →+* B :=
  Localization.awayLift (ev c b) _ (by rw [ev_x0]; exact isUnit_one)
noncomputable def ae (c : R →+* B) (b : B) : A R →+* B :=
  (lev c b).comp (algebraMap (A R) (L R))

lemma lev_alg (c : R →+* B) (b : B) (p : MvPolynomial (Fin 2) R) :
    lev c b (algebraMap _ (L R) p) = ev c b p := by
  unfold lev
  exact IsLocalization.Away.lift_eq _ _ _

lemma ae_frac (c : R →+* B) (b : B) (n : ℕ) (p : MvPolynomial (Fin 2) R) (hp : p ∈ gr R n) :
    ae c b (frac R n p hp) = ev c b p := by
  unfold ae frac lev
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
    Localization.awayLift_mk (v := 1) (hv := by rw [ev_x0, mul_one])]
  simp

lemma ae_nat {D : Type*} [CommRing D] (d : B →+* D) (c : R →+* B) (b : B) :
    d.comp (ae c b) = ae (d.comp c) (d b) := by
  have h' : d.comp (ev c b) = ev (d.comp c) (d b) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ev]
    · intro i
      fin_cases i <;> simp [ev]
  have h : d.comp (lev c b) = lev (d.comp c) (d b) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (x R 0))
    apply RingHom.ext
    intro p
    simpa only [RingHom.comp_apply, lev_alg] using DFunLike.congr_fun h' p
  exact congrArg (fun k => k.comp (algebraMap (A R) (L R))) h

variable (R)
noncomputable def coeff : R →+* A R :=
  (HomogeneousLocalization.fromZeroRingHom (gr R) (Submonoid.powers (x R 0))).comp
    ((GradedRing.projZeroRingHom' (gr R)).comp MvPolynomial.C)

lemma j_over : j R ≫ (projectiveSpaceOver R 1).hom = Spec.map (CommRingCat.ofHom (coeff R)) := by
  change Proj.awayι (gr R) _ (x_mem R 0) _ ≫ (Proj.toSpecZero (gr R) ≫ _) = _
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

lemma C_mem (r : R) : MvPolynomial.C r ∈ gr R 0 := MvPolynomial.isHomogeneous_C (Fin 2) r

lemma ae_coeff (c : R →+* B) (b : B) (r : R) : ae c b (coeff R r) = c r := by
  have hc : coeff R r = frac R 0 (MvPolynomial.C r) (C_mem R r) := by
    have hz : (GradedRing.projZeroRingHom' (gr R)) (MvPolynomial.C r) = ⟨MvPolynomial.C r, C_mem R r⟩ := by
      apply Subtype.ext
      rw [GradedRing.coe_projZeroRingHom'_apply, GradedRing.projZeroRingHom_apply]
      exact DirectSum.decompose_of_mem_same (gr R) (C_mem R r)
    change HomogeneousLocalization.fromZeroRingHom (gr R) _ ((GradedRing.projZeroRingHom' (gr R)) (MvPolynomial.C r)) = _
    rw [hz]
    rfl
  rw [hc, ae_frac]
  simp [ev]

lemma cover : (⨆ i, Proj.basicOpen (gr R) (x R i)) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1, x_mem R i⟩)
  apply top_unique
  intro p
  suffices p ∈ Algebra.adjoin (↥(gr R 0)) (Set.range (x R)) from fun _ => this
  induction p using MvPolynomial.induction_on with
  | C r => exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C r, C_mem R r⟩ : gr R 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

abbrev diag : R →+* R × R := (RingHom.id R).prod (RingHom.id R)
noncomputable abbrev source : Over (Spec (CommRingCat.of R)) := Over.mk (Spec.map (CommRingCat.ofHom (diag R)))
noncomputable abbrev target := projectiveSpaceOver R 1

set_option maxHeartbeats 1000000 in
lemma jo {D : Type u} [CommRing D] (c : R →+* D) (b : D) :
    (Spec.map (CommRingCat.ofHom (ae c b)) ≫ j R) ≫ (target R).hom = Spec.map (CommRingCat.ofHom c) := by
  let t : Proj (gr R) ⟶ Spec (CommRingCat.of R) := (target R).hom
  change (Spec.map (CommRingCat.ofHom (ae c b)) ≫ j R) ≫ t = _
  rw [Category.assoc, show j R ≫ t = _ from j_over R, ← Spec.map_comp]
  have h : (ae c b).comp (coeff R) = c := RingHom.ext (ae_coeff R c b)
  exact congrArg (fun d : R →+* D => Spec.map (CommRingCat.ofHom d)) h

noncomputable def morph (s : R) : source R ⟶ target R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ae (diag R) (0,s))) ≫ j R) (jo R _ _)

lemma e_surj : Function.Surjective (ae (diag R) (0, (1 : R))) := by
  rintro ⟨a,b⟩
  refine ⟨coeff R a + coeff R (b-a) * frac R 1 (x R 1) (x_mem R 1), ?_⟩
  simp only [map_add, map_mul, ae_coeff, ae_frac, ev_x1]
  change (a + (b-a)*0, a + (b-a)*1) = (a,b)
  simp [add_comm a]

noncomputable def g : MvPolynomial (Fin 2) R := x R 1 * (x R 1 - x R 0)
lemma g_mem : g R ∈ gr R 2 :=
  SetLike.mul_mem_graded (x_mem R 1) (sub_mem (x_mem R 1) (x_mem R 0))

set_option maxHeartbeats 1000000 in
lemma projective_source : ProjectiveOver R (source R) := by
  let e := Spec.map (CommRingCat.ofHom (ae (diag R) (0, (1 : R))))
  have hc : IsClosedImmersion e := IsClosedImmersion.spec_of_surjective _ (e_surj R)
  refine ⟨1, morph R 1, ?_⟩
  change IsClosedImmersion (e ≫ j R)
  apply IsClosedImmersion.of_isPreimmersion
  let U := Proj.basicOpen (gr R) (g R)
  have hr : Set.range (j R) = (Proj.basicOpen (gr R) (x R 0) : Set (Proj (gr R))) := by
    have hh := Proj.opensRange_awayι (gr R) (x R 0) (x_mem R 0) (by omega)
    exact congrArg (fun V : (Proj (gr R)).Opens => (V : Set (Proj (gr R)))) hh
  have hsub : (U : Set (Proj (gr R)))ᶜ ⊆ Set.range (j R) := by
    intro y hy
    rw [hr]
    by_contra h0
    have htop : y ∈ (⨆ i, Proj.basicOpen (gr R) (x R i)) := by rw [cover]; trivial
    rw [TopologicalSpace.Opens.mem_iSup] at htop
    obtain ⟨i, hi⟩ := htop
    have h1 : y ∈ Proj.basicOpen (gr R) (x R 1) := by
      fin_cases i
      · exact False.elim (h0 hi)
      · exact hi
    apply hy
    change g R ∉ y.asHomogeneousIdeal.toIdeal
    change x R 1 ∉ y.asHomogeneousIdeal.toIdeal at h1
    change ¬ x R 0 ∉ y.asHomogeneousIdeal.toIdeal at h0
    have hz := not_not.mp h0
    intro hg
    rcases y.isPrime.mem_or_mem hg with h | h
    · exact h1 h
    · exact h1 (by simpa using Ideal.add_mem _ h hz)
  have hs : Set.range (e ≫ j R) ⊆ (U : Set (Proj (gr R)))ᶜ := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    change ¬ j R (e z) ∈ U
    rw [← Scheme.Hom.mem_preimage]
    change ¬ e z ∈ (TopologicalSpace.Opens.map (Proj.awayι (gr R) _ (x_mem R 0) (by omega)).base).obj (Proj.basicOpen (gr R) (g R))
    rw [Proj.awayι_preimage_basicOpen (gr R) (x_mem R 0) (by omega) (g_mem R) (by omega)]
    change ¬ ae (diag R) (0,(1 : R)) (frac R 2 (g R ^ 1) (by simpa using g_mem R)) ∉ z.asIdeal
    rw [ae_frac, pow_one]
    have hz : ev (diag R) (0,(1 : R)) (g R) = 0 := by
      rw [g, map_mul, map_sub, ev_x0, ev_x1]
      ext <;> simp
    rw [hz]
    exact not_not_intro (Ideal.zero_mem _)
  obtain ⟨C, hC, hCe⟩ := (j R).isEmbedding.isInducing.image_eq_isClosed_inter_range e.isClosedEmbedding.isClosed_range
  have he : Set.range (e ≫ j R) = C ∩ Set.range (j R) := by
    rw [← hCe]
    change Set.range ((j R) ∘ e) = _
    exact Set.range_comp _ _
  have he' : Set.range (e ≫ j R) = C ∩ (U : Set (Proj (gr R)))ᶜ := by
    exact Set.Subset.antisymm (fun y hy => ⟨(he ▸ hy).1, hs hy⟩) (fun y hy => he.symm ▸ ⟨hy.1, hsub hy.2⟩)
  rw [he']
  exact hC.inter U.isOpen.isClosed_compl

section
variable {S T : Scheme.{u}} (q : T ⟶ S) {X Y : Over S} (f : X ⟶ Y)

lemma map_fst : ((Over.pullback q).map f).left ≫ pullback.fst Y.hom q = pullback.fst X.hom q ≫ f.left :=
  pullback.lift_fst _ _ _
lemma map_snd : ((Over.pullback q).map f).left ≫ pullback.snd Y.hom q = pullback.snd X.hom q :=
  pullback.lift_snd _ _ _

lemma constant_of_compat (p : T ⟶ Y.left) (hp : p ≫ Y.hom = q)
    (he : pullback.fst X.hom q ≫ f.left = pullback.snd X.hom q ≫ p) :
    ConstantOver ((Over.pullback q).map f) := by
  refine ⟨pullback.lift p (𝟙 _) (by simpa using hp), pullback.lift_snd _ _ _, ?_⟩
  change pullback.snd X.hom q ≫ pullback.lift p (𝟙 _) _ = _
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, map_fst q f, he]
  · rw [Category.assoc, pullback.lift_snd, map_snd q f, Category.comp_id]

lemma compare_at (a b : T ⟶ X.left) (ha : a ≫ X.hom = q) (hb : b ≫ X.hom = q)
    (hc : ConstantOver ((Over.pullback q).map f)) : a ≫ f.left = b ≫ f.left := by
  obtain ⟨p, _, hp⟩ := hc
  have hh (c : T ⟶ X.left) (h : c ≫ X.hom = q) :
      c ≫ f.left = p ≫ pullback.fst Y.hom q := by
    let l : T ⟶ pullback X.hom q := pullback.lift c (𝟙 _) (by simpa using h)
    have h' := congrArg (fun k => l ≫ k ≫ pullback.fst Y.hom q) hp
    change l ≫ (pullback.snd X.hom q ≫ p) ≫ pullback.fst Y.hom q = _ at h'
    rw [Category.assoc, ← Category.assoc l, show l ≫ pullback.snd X.hom q = 𝟙 T from pullback.lift_snd _ _ _, Category.id_comp, map_fst q f,
      ← Category.assoc, show l ≫ pullback.fst X.hom q = c from pullback.lift_fst _ _ _] at h'
    exact h'.symm
  exact (hh a ha).trans (hh b hb).symm
end

noncomputable def global {D : Type u} [CommRing D] {Z : Scheme.{u}} (p : Z ⟶ Spec (CommRingCat.of D)) : D →+* Γ(Z, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of D)).inv ≫ p.appTop).hom

lemma global_comp {D E : Type u} [CommRing D] [CommRing E] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (CommRingCat.of E)) (c : D →+* E) :
    global (p ≫ Spec.map (CommRingCat.ofHom c)) = (global p).comp c := by
  unfold global
  rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

lemma in_spec {D : Type u} [CommRing D] {Z : Scheme.{u}}
    (p q : Z ⟶ Spec (CommRingCat.of D)) (h : global p = global q) : p = q := by
  apply ext_to_Spec
  exact CommRingCat.hom_ext h

set_option maxHeartbeats 1000000 in
lemma special_constant [IsLocalRing R] (s : R) (hs : IsLocalRing.residue R s = 0) :
    ConstantOver ((specialBaseChange R).map (morph R s)) := by
  let q := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  apply constant_of_compat q (morph R s) (Spec.map (CommRingCat.ofHom (ae (IsLocalRing.residue R) 0)) ≫ j R)
  · exact jo R _ _
  · let a := pullback.fst (source R).hom q
    let b := pullback.snd (source R).hom q
    change a ≫ Spec.map (CommRingCat.ofHom (ae (diag R) (0,s))) ≫ j R =
      b ≫ Spec.map (CommRingCat.ofHom (ae (IsLocalRing.residue R) 0)) ≫ j R
    rw [← Category.assoc, ← Category.assoc b]
    congr 1
    apply in_spec
    rw [global_comp, global_comp, ae_nat, ae_nat, map_zero]
    have h : (global a).comp (diag R) = (global b).comp (IsLocalRing.residue R) := by
      rw [← global_comp, ← global_comp]
      exact congrArg global (pullback.condition (f := (source R).hom) (g := q))
    rw [h]
    have hzero : global a (0,s) = 0 := by
      have v := DFunLike.congr_fun h s
      change global a (s,s) = global b (IsLocalRing.residue R s) at v
      rw [hs, map_zero] at v
      have mul_eq : (0,s) = (s,s) * ((0,1) : R × R) := by ext <;> simp
      rw [mul_eq, map_mul, v, zero_mul]
    rw [hzero]

set_option maxHeartbeats 1000000 in
lemma generic_nonconstant [IsDomain R] (s : R) (hs : s ≠ 0) :
    ¬ ConstantOver ((genericBaseChange R).map (morph R s)) := by
  intro hc
  let c := algebraMap R (FractionRing R)
  let q := Spec.map (CommRingCat.ofHom c)
  let d₁ := c.comp (RingHom.fst R R)
  let d₂ := c.comp (RingHom.snd R R)
  have ha (d : R × R →+* FractionRing R) (hd : d.comp (diag R) = c) :
      Spec.map (CommRingCat.ofHom d) ≫ (source R).hom = q := by
    change Spec.map (CommRingCat.ofHom d) ≫ Spec.map (CommRingCat.ofHom (diag R)) = q
    rw [← Spec.map_comp]
    exact congrArg (fun v => Spec.map (CommRingCat.ofHom v)) hd
  have h := compare_at q (morph R s) (Spec.map (CommRingCat.ofHom d₁)) (Spec.map (CommRingCat.ofHom d₂)) (ha _ rfl) (ha _ rfl) hc
  change Spec.map (CommRingCat.ofHom d₁) ≫ Spec.map (CommRingCat.ofHom (ae (diag R) (0,s))) ≫ j R =
    Spec.map (CommRingCat.ofHom d₂) ≫ Spec.map (CommRingCat.ofHom (ae (diag R) (0,s))) ≫ j R at h
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, cancel_mono] at h
  have hr : d₁.comp (ae (diag R) (0,s)) = d₂.comp (ae (diag R) (0,s)) := by
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  rw [ae_nat, ae_nat] at hr
  have hv := DFunLike.congr_fun hr (frac R 1 (x R 1) (x_mem R 1))
  rw [ae_frac, ae_frac, ev_x1, ev_x1] at hv
  change c 0 = c s at hv
  exact hs ((IsFractionRing.injective R (FractionRing R) hv).symm)

end ProjectiveCounter

open ProjectiveCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299885.main) := by
  intro h
  let I : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R := ULift.{u_1} (PadicInt 2)
  let e : PadicInt 2 ≃+* R := ULift.ringEquiv.symm
  let dom : IsDomain R := e.symm.injective.isDomain _
  let d : IsDiscreteValuationRing R := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  obtain ⟨s, hs⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hz : IsLocalRing.residue R s = 0 := by
    change s ∈ RingHom.ker (IsLocalRing.residue R)
    rw [IsLocalRing.ker_residue, hs.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton s)
  have ht : ProjectiveOver R (target R) := ⟨1, 𝟙 _, by change IsClosedImmersion (𝟙 (target R).left); infer_instance⟩
  exact (h R).2.2 _ _ (morph R s) (projective_source R) ht
    (generic_nonconstant R s hs.ne_zero) (special_constant R s hz)
