import OMAStatements.S_mo_196244

open CategoryTheory Opposite TopologicalSpace Limits

namespace OMA196244

lemma freeRes {C : Type} [Category C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{0})
    [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
    {I : Type} [Fintype I] {U V : Cᵒᵖ} (f : U ⟶ V)
    (h : Function.Surjective (fun s => R.obj.map f s)) :
    Function.Surjective (fun s => (SheafOfModules.free (R := R) I).val.map f s) := by
  classical
  let A := SheafOfModules.unit R
  let P : I → SheafOfModules R := fun _ => A
  let π (i : I) : (∐ P) ⟶ A := Sigma.desc (fun j => if j = i then 𝟙 A else 0)
  have hπ (i j : I) : Sigma.ι P j ≫ π i = if j = i then 𝟙 A else 0 := by simp [π]
  have htotal : (∑ i : I, π i ≫ Sigma.ι P i) = 𝟙 (∐ P) := by
    apply Sigma.hom_ext
    intro j
    simp only [Preadditive.comp_sum, ← Category.assoc, hπ, Category.comp_id]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
      exact Category.id_comp _
    · intro i _ hne
      simp [Ne.symm hne]
    · simp
  change Function.Surjective (fun s => (∐ P).val.map f s)
  intro s
  choose t ht using fun i => h ((π i).val.app V s)
  let z (i : I) : (∐ P).val.obj U := (Sigma.ι P i).val.app U (t i)
  refine ⟨∑ i : I, z i, ?_⟩
  let E := SheafOfModules.evaluation (R := R) V
  have : E.Additive := ⟨by intros; rfl⟩
  have hev : E.map (∑ i : I, π i ≫ Sigma.ι P i) = E.map (𝟙 (∐ P)) :=
    congrArg (fun k : (∐ P) ⟶ (∐ P) => E.map k) htotal
  rw [Functor.map_sum, E.map_id] at hev
  simp only [E.map_comp] at hev
  let M := (∐ P).val.obj V
  have hev' : (∑ i : I, (π i).val.app V ≫ (Sigma.ι P i).val.app V) = 𝟙 M := hev
  let ev : (M ⟶ M) →+ M := ⟨⟨fun k => k s, rfl⟩, fun _ _ => rfl⟩
  have happ : ev (∑ i : I, (π i).val.app V ≫ (Sigma.ι P i).val.app V) = ev (𝟙 M) :=
    congrArg (fun k => ev k) hev'
  rw [map_sum] at happ
  have hs : (∑ i : I, (Sigma.ι P i).val.app V ((π i).val.app V s)) = s := happ
  change ((∐ P).val.map f).hom (∑ i : I, z i) = s
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hs
  have hn := CategoryTheory.congr_fun ((Sigma.ι P i).val.naturality f) (t i)
  change (Sigma.ι P i).val.app V (R.obj.map f (t i)) = _ at hn
  have hti : R.obj.map f (t i) = (π i).val.app V s := ht i
  exact hn.symm.trans (congrArg (fun w : R.obj.obj V => (Sigma.ι P i).val.app V w) hti)

lemma terminalGenerators {C : Type} [Category C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{0})
    [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
    {M : SheafOfModules.{0} R} (q : SheafOfModules.unit R ⟶ M) [Epi q] :
    ∃ g : M.GeneratingSections, g.IsFiniteType := by
  let g : M.GeneratingSections := {
    I := Unit
    s := fun _ => M.unitHomEquiv q
    epi := by
      let k := M.freeHomEquiv.symm (fun _ : Unit => M.unitHomEquiv q)
      let i := SheafOfModules.ιFree (R := R) ()
      have e : i ≫ k = q := by
        change SheafOfModules.ιFree () ≫ M.freeHomEquiv.symm _ = q
        rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
        simp
      constructor
      intro Z f g h
      have h' : i ≫ (k ≫ f) = i ≫ (k ≫ g) := congrArg (fun z => i ≫ z) h
      rw [← Category.assoc, ← Category.assoc, e] at h'
      exact (cancel_epi q).mp h' }
  exact ⟨g, ⟨inferInstanceAs (Finite Unit)⟩⟩

inductive Pt
  | a | b | c | d
  deriving DecidableEq

open Pt

instance : TopologicalSpace Pt where
  IsOpen s := (a ∈ s → ∀ x, x ∈ s) ∧ (∀ x, x ∈ s → d ∈ s)
  isOpen_univ := ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  isOpen_inter _ _ hs ht := ⟨fun h x => ⟨hs.1 h.1 x, ht.1 h.2 x⟩,
    fun x h => ⟨hs.2 x h.1, ht.2 x h.2⟩⟩
  isOpen_sUnion _ hS := ⟨fun ⟨s, hs, ha⟩ x => ⟨s, hs, (hS s hs).1 ha x⟩,
    fun x ⟨s, hs, hx⟩ => ⟨s, hs, (hS s hs).2 x hx⟩⟩

abbrev X := TopCat.of Pt
abbrev Y := TopCat.of {x : Pt // x ≠ d}

abbrev incl : Y ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

abbrev V : Opens X := ⟨{x | x ≠ a}, ⟨fun h => (h rfl).elim, fun _ _ => by decide⟩⟩
abbrev T : Opens X := ⊤

lemma top_of_a (U : Opens X) (h : a ∈ U) : U = ⊤ := by
  ext x
  exact iff_of_true (U.isOpen.1 h x) trivial

abbrev K := TopCommRingCat.of ℤ

noncomputable def rings (T : TopCat.{0}) : CategoryTheory.Sheaf (Opens.grothendieckTopology T) RingCat.{0} where
  obj := T.presheafToTopCommRing K ⋙ forget₂ CommRingCat RingCat
  property := by
    apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat)).mpr
    exact (TopCat.sheafToTop (X := T) (TopCat.of ℤ)).property

noncomputable abbrev R := rings X
noncomputable abbrev B : CategoryTheory.Sheaf (Opens.grothendieckTopology Pt) RingCat.{0} :=
  (TopCat.Sheaf.pushforward RingCat incl).obj (rings Y)

abbrev cut (U : Opens X) : Opens Y := (Opens.map incl).obj U

abbrev cutIn (U : Opens X) : C(cut U, U) :=
  ⟨fun y => ⟨y.val.val, y.property⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

noncomputable def rho : R ⟶ B where
  hom := {
    app := fun U => RingCat.ofHom {
      toFun := fun s => TopCat.ofHom (s.hom.comp (cutIn U.unop))
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
    naturality := by
      intro U W f
      apply RingCat.hom_ext
      apply RingHom.ext
      intro s
      apply TopCat.Hom.ext
      apply ContinuousMap.ext
      intro x
      rfl }

noncomputable def F : SheafOfModules.{0} R :=
  (SheafOfModules.restrictScalars rho).obj (SheafOfModules.unit B)

noncomputable def q : SheafOfModules.unit R ⟶ F := F.unitHomEquiv.symm ⟨fun U => (1 : B.obj.obj U), by
  intro U W f
  exact map_one (B.obj.map f).hom⟩

lemma q_app (U : Opens X) (s : R.obj.obj (op U)) :
    (q.val.app (op U) s : B.obj.obj (op U)) = rho.hom.app (op U) s := by
  change rho.hom.app (op U) s * 1 = rho.hom.app (op U) s
  exact mul_one _

lemma constR {U : Opens X} (s : C(U, ℤ)) (p : U) (hd : d ∈ U) : s p = s ⟨d, hd⟩ := by
  obtain ⟨W, hW, he⟩ := isOpen_induced_iff.mp (s.continuous.isOpen_preimage _ (isOpen_discrete {s p}))
  have hp : p.val ∈ W := by rw [← Set.mem_preimage, he]; simp
  have h := hW.2 p.val hp
  have hh : (⟨d, hd⟩ : U) ∈ s ⁻¹' {s p} := by rw [← he]; exact h
  exact (Set.mem_singleton_iff.mp hh).symm

lemma constB {U : Opens X} (s : C(cut U, ℤ)) (ha : a ∈ U) (p : cut U) :
    s p = s ⟨⟨a, by decide⟩, ha⟩ := by
  obtain ⟨W, hW, he⟩ := isOpen_induced_iff.mp
    (s.continuous.isOpen_preimage _ (isOpen_discrete {s (⟨⟨a, by decide⟩, ha⟩ : cut U)}))
  obtain ⟨Z, hZ, hz⟩ := isOpen_induced_iff.mp hW
  have haZ : a ∈ Z := by
    change (⟨a, by decide⟩ : Y) ∈ Subtype.val ⁻¹' Z
    rw [hz]
    change (⟨⟨a, by decide⟩, ha⟩ : cut U) ∈ Subtype.val ⁻¹' W
    rw [he]
    simp
  have hp : p ∈ s ⁻¹' {s (⟨⟨a, by decide⟩, ha⟩ : cut U)} := by
    rw [← he]
    change p.val ∈ W
    rw [← hz]
    exact hZ.1 haZ p.val.val
  exact Set.mem_singleton_iff.mp hp

abbrev near (x : Pt) (hx : x ≠ a) : Opens X :=
  ⟨{y | y = x ∨ y = d}, ⟨fun h => (h.elim (fun h => hx h.symm) (by decide)).elim,
    fun _ _ => Or.inr rfl⟩⟩

abbrev bfun {U : Opens X} (s : B.obj.obj (op U)) : C(cut U, ℤ) :=
  (show TopCat.of (cut U) ⟶ TopCat.of ℤ from s).hom

lemma localLift (U : Opens X) (s : B.obj.obj (op U)) (x : Pt) (hx : x ∈ U) :
    ∃ (W : Opens X) (h : W ≤ U) (t : R.obj.obj (op W)),
      q.val.app (op W) t = (B.obj.map (homOfLE h).op) s ∧ x ∈ W := by
  by_cases hxa : x = a
  · subst x
    refine ⟨U, le_rfl, TopCat.ofHom (ContinuousMap.const _ (bfun s ⟨⟨a, by decide⟩, hx⟩)), ?_, hx⟩
    refine (q_app U _).trans ?_
    apply TopCat.Hom.ext
    apply ContinuousMap.ext
    intro p
    change bfun s ⟨⟨a, by decide⟩, hx⟩ = bfun s p
    exact (constB (bfun s) hx p).symm
  · have hn : near x hxa ≤ U := fun y hy => hy.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ U.isOpen.2 x hx)
    by_cases hxd : x = d
    · refine ⟨near x hxa, hn, 0, ?_, Or.inl rfl⟩
      apply TopCat.Hom.ext
      apply ContinuousMap.ext
      intro p
      exact (p.val.property (p.property.elim (·.trans hxd) id)).elim
    · refine ⟨near x hxa, hn, TopCat.ofHom (ContinuousMap.const _ (bfun s ⟨⟨x, hxd⟩, hx⟩)), ?_, Or.inl rfl⟩
      refine (q_app (near x hxa) _).trans ?_
      apply TopCat.Hom.ext
      apply ContinuousMap.ext
      intro p
      change bfun s ⟨⟨x, hxd⟩, hx⟩ = bfun s ⟨p.val, hn p.property⟩
      apply congrArg (bfun s)
      apply Subtype.ext
      apply Subtype.ext
      exact (p.property.resolve_right p.val.property).symm

noncomputable def qOver : SheafOfModules.unit (R.over T) ⟶ F.over T :=
  (SheafOfModules.overFunctor R T).map q

instance : Epi qOver := by
  apply (SheafOfModules.toSheaf (R.over T)).epi_of_epi_map
  apply (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat _).mp
  constructor
  intro U s
  rw [GrothendieckTopology.mem_over_iff]
  apply (Opens.mem_grothendieckTopology Pt).mpr
  intro x hx
  obtain ⟨W, hw, t, ht, hxw⟩ := localLift U.left s x hx
  refine ⟨W, homOfLE hw, (Sieve.overEquiv_iff _ _).mpr ?_, hxw⟩
  exact ⟨t, ht⟩

lemma finiteF : F.IsFiniteType := by
  obtain ⟨g, hg⟩ := terminalGenerators (R.over T) qOver
  let G : F.LocalGeneratorsData := {
    I := Unit
    X := fun _ => T
    coversTop := (Opens.coversTop_iff X _).mpr (by simp [IsOpenCover])
    generators := fun _ => g }
  exact ⟨⟨G, ⟨fun _ => hg⟩⟩⟩

lemma ringRes : Function.Surjective (fun s => R.obj.map (homOfLE (le_top : V ≤ T)).op s) := by
  intro s
  let g : C(V, ℤ) := (show TopCat.of V ⟶ TopCat.of ℤ from s).hom
  have hd : d ∈ V := show d ≠ a from by decide
  refine ⟨TopCat.ofHom (ContinuousMap.const T (g ⟨d, hd⟩)), ?_⟩
  apply TopCat.Hom.ext
  apply ContinuousMap.ext
  intro p
  exact (constR g p hd).symm

lemma discreteCut : DiscreteTopology (cut V : Type) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro p
  have hpa : p.val.val ≠ a := p.property
  have hc : Continuous (fun z : cut V => z.val.val) := continuous_subtype_val.comp continuous_subtype_val
  have ho := hc.isOpen_preimage _ (near p.val.val hpa).isOpen
  convert ho using 1
  ext z
  change z = p ↔ z.val.val = p.val.val ∨ z.val.val = d
  simp only [z.val.property, or_false]
  exact ⟨fun h => congrArg (fun z : cut V => z.val.val) h, fun h => Subtype.ext (Subtype.ext h)⟩

noncomputable def bad : B.obj.obj (op V) := by
  haveI := discreteCut
  let g : C(cut V, ℤ) := ⟨fun z => if z.val.val = c then (1 : ℤ) else 0, continuous_of_discreteTopology⟩
  exact TopCat.ofHom g

lemma noLift (u : B.obj.obj (op T)) : (B.obj.map (homOfLE (le_top : V ≤ T)).op) u ≠ bad := by
  intro h
  let vb : cut V := ⟨⟨b, by decide⟩, show b ≠ a from by decide⟩
  let vc : cut V := ⟨⟨c, by decide⟩, show c ≠ a from by decide⟩
  let tb : cut T := ⟨vb.val, trivial⟩
  let tc : cut T := ⟨vc.val, trivial⟩
  have hb : bfun u tb = (0 : ℤ) := congrArg (fun s : B.obj.obj (op V) => bfun s vb) h
  have hc : bfun u tc = (1 : ℤ) := congrArg (fun s : B.obj.obj (op V) => bfun s vc) h
  have he := (constB (bfun u) (show a ∈ T from trivial) tb).trans
    (constB (bfun u) (show a ∈ T from trivial) tc).symm
  exact zero_ne_one (hb.symm.trans (he.trans hc))

end OMA196244

open OMA196244

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196244.main) := by
  intro h
  obtain ⟨U, hU, n, φ, hs⟩ := h X R F finiteF Pt.a
  obtain rfl : U = T := top_of_a U hU
  let tObj : Over T := Over.mk (homOfLE (le_rfl : T ≤ T))
  let vObj : Over T := Over.mk (homOfLE (le_top : V ≤ T))
  let f : op tObj ⟶ op vObj := (Over.homMk (homOfLE (le_top : V ≤ T))).op
  obtain ⟨s, hS⟩ := hs V le_top bad
  obtain ⟨t, hT⟩ := freeRes (R.over T) (I := ULift.{0} (Fin n)) f ringRes s
  have hh := CategoryTheory.congr_fun (φ.val.naturality f) t
  have hEq : (F.over T).val.map f (φ.val.app (op tObj) t) = bad :=
    hh.symm.trans ((congrArg (fun z => φ.val.app (op vObj) z) hT).trans hS)
  exact noLift (φ.val.app (op tObj) t) hEq