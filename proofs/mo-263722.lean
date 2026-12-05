import OMAStatements.S_mo_263722

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Function
namespace OMA
universe u
variable {X : Scheme.{u}}

def openPsh {Y : TopCat.{u}} (W : Opens Y) : TopCat.Presheaf (Type u) Y where
  obj V := ULift.{u} (unop V ⟶ W)
  map f := ↾fun t => ⟨f.unop ≫ t.down⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

lemma openPsh_sheaf {Y : TopCat.{u}} (W : Opens Y) : (openPsh W).IsSheaf := by
  apply TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types
  intro ι V s hs
  let t : (openPsh W).obj (op (⨆ i, V i)) := ⟨homOfLE (iSup_le fun i => leOfHom (s i).down)⟩
  exact ⟨t, fun i => ULift.ext _ _ (Subsingleton.elim _ _), fun a _ => ULift.ext _ _ (Subsingleton.elim _ _)⟩

def openSh {Y : TopCat.{u}} (W : Opens Y) : TopCat.Sheaf (Type u) Y := ⟨openPsh W, openPsh_sheaf W⟩

lemma not_loc (W : X.Opens) (hW : ¬ IsClosed (W : Set X)) :
    ¬ S_mo_263722.IsLocallyConstantSheaf X (openSh W) := by
  classical
  have hn : ¬ closure (W : Set X) ⊆ W := fun h => hW (closure_eq_iff_isClosed.mp (Set.Subset.antisymm h subset_closure))
  obtain ⟨x, hx, hxW⟩ := Set.not_subset.mp hn
  intro h
  obtain ⟨V, hxV, hV⟩ := h x
  let Y : TopCat := (V : Scheme).carrier
  let f : Y ⟶ X.carrier := V.ι.base
  let hf : Topology.IsOpenEmbedding (ConcreteCategory.hom f) := V.ι.isOpenEmbedding
  let N := (hf.sheafPullback (Type u)).obj (openSh W)
  obtain ⟨A, ⟨e⟩⟩ := hV.mem_essImage
  let e' := ((hf.sheafPullbackIso (Type u)).app (openSh W)).symm ≪≫ e.symm
  let J := Opens.grothendieckTopology Y
  have inj : ∀ a : A, False := by
    intro a
    let z := (toSheafify J ((Functor.const _).obj A)).app (op ⊤) a
    let q := e'.inv.hom.app (op ⊤) z
    have q' : ULift.{u} (hf.functor.obj ⊤ ⟶ W) := q
    apply hxW
    exact leOfHom q'.down (show x ∈ hf.functor.obj ⊤ from ⟨⟨x,hxV⟩, trivial, rfl⟩)
  let p : (Functor.const _).obj A ⟶ (openPsh (Y := Y) ⊥) :=
    {app := fun _ => ↾fun a => False.elim (inj a), naturality := fun _ _ _ => by ext a; exact (inj a).elim }
  let g := ((sheafificationAdjunction J (Type u)).homEquiv _ (openSh (Y := Y) ⊥)).symm p
  obtain ⟨y, hyV, hyW⟩ := (mem_closure_iff.mp hx) V V.isOpen hxV
  let B := (Opens.map f).obj W
  let q : N.obj.obj (op B) := ⟨homOfLE (by rintro _ ⟨b,hb,rfl⟩; exact hb)⟩
  let t := (e'.hom ≫ g).hom.app (op B) q
  have t' : ULift.{u} (B ⟶ ⊥) := t
  exact leOfHom t'.down (show (⟨y,hyV⟩ : Y) ∈ B from hyW)

abbrev Mods (X : Scheme.{u}) := SheafOfModules.{u} X.ringCatSheaf
noncomputable abbrev FM (W : X.Opens) : Mods X := S_mo_263722.freeModule X (openSh W)
abbrev Sec (M : Mods X) (W : X.Opens) := (M.val.obj (op W) : Type u)

noncomputable def fact (W : X.Opens) (M : Mods X) : (FM W ⟶ M) ≃ Sec M W := by
  let adj := (PresheafOfModules.freeAdjunction X.ringCatSheaf.obj).comp (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj))
  refine (adj.homEquiv (openPsh W) M).trans ?_
  refine { toFun := fun f => f.app (op W) ⟨𝟙 W⟩,
           invFun := fun s => { app := fun V => ↾fun t => M.val.map t.down.op s, naturality := ?_ },
           left_inv := ?_, right_inv := ?_ }
  · intro V T f
    ext t
    change M.val.map (f.unop ≫ t.down).op s = M.val.map f (M.val.map t.down.op s)
    exact M.val.map_comp_apply t.down.op f s
  · intro f
    ext V t
    exact (CategoryTheory.congr_fun (f.naturality t.down.op) (⟨𝟙 W⟩ : (openPsh W).obj (op W))).symm
  · intro s
    change M.val.map (𝟙 (op W)) s = s
    rw [PresheafOfModules.map_id]
    rfl

lemma fact_comp (W : X.Opens) {M N : Mods X} (f : FM W ⟶ M) (g : M ⟶ N) :
    fact W N (f ≫ g) = g.val.app (op W) (fact W M f) := by
  let adj := (PresheafOfModules.freeAdjunction X.ringCatSheaf.obj).comp (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj))
  have h := adj.homEquiv_naturality_right (X := openPsh W) (Y := M) (Y' := N) f g
  exact CategoryTheory.congr_fun (NatTrans.congr_app h (op W)) (⟨𝟙 W⟩ : (openPsh W).obj (op W))

noncomputable abbrev sh (M : Mods X) : TopCat.Sheaf AddCommGrpCat.{u} X.carrier := (SheafOfModules.toSheaf _).obj M
lemma empty_sub (M : Mods X) : Subsingleton (Sec M ⊥) := by
  constructor
  intro a b
  exact (sh M).eq_of_locally_eq' (U := fun i : Empty => i.elim) ⊥ (fun i => i.elim) bot_le a b (fun i => i.elim)

lemma glue_exists (M : Mods X) {I : Type u} (V : I → X.Opens) (hV : Pairwise (Disjoint on V))
    (W : X.Opens) (j : ∀ i, V i ⟶ W) (hj : W ≤ ⨆ i, V i) (s : ∀ i, Sec M (V i)) :
    ∃ a : Sec M W, ∀ i, M.val.map (j i).op a = s i := by
  apply ExistsUnique.exists
  apply (sh M).existsUnique_gluing' V W j hj s
  intro i k
  by_cases h : i = k
  · subst k
    have he : (Opens.infLELeft (V i) (V i)).op = (Opens.infLERight (V i) (V i)).op := Subsingleton.elim _ _
    simp only [he]
  · have hs : Subsingleton (Sec M (V i ⊓ V k)) := by
      rw [disjoint_iff.mp (hV h)]
      exact empty_sub M
    exact hs.elim _ _

noncomputable def whole (M : Mods X) (s : Sec M ⊤) : M.sections where
  val V := M.val.map (homOfLE (show unop V ≤ ⊤ from le_top)).op s
  property := by
    intro V T f
    let j (A : (X.Opens)ᵒᵖ) : op ⊤ ⟶ A := (homOfLE (show unop A ≤ ⊤ from le_top)).op
    change M.val.map f (M.val.map (j V) s) = M.val.map (j T) s
    exact (M.val.map_comp_apply (j V) f s).symm.trans (PresheafOfModules.congr_map_apply _ (Subsingleton.elim _ _) _)

lemma extend_exists (M : Mods X) (V : X.Opens) (hV : IsClopen (V : Set X)) (s : Sec M V) :
    ∃ t : M.sections, t.val (op V) = s := by
  let V' : X.Opens := ⟨(V : Set X)ᶜ, hV.isClosed.isOpen_compl⟩
  let O : ULift.{u} Bool → X.Opens := fun b => if b.down then V else V'
  have hd : Disjoint V' V := by
    rw [disjoint_iff]
    ext x
    change (x ∉ V ∧ x ∈ V) ↔ False
    simp [and_comm]
  have hO : Pairwise (Disjoint on O) := by
    rintro ⟨i⟩ ⟨j⟩ hij
    cases i <;> cases j
    · exact False.elim (hij rfl)
    · exact hd
    · exact hd.symm
    · exact False.elim (hij rfl)
  have htop : (⊤ : X.Opens) ≤ ⨆ i, O i := by
    intro x hx
    rw [Opens.mem_iSup]
    by_cases h : x ∈ V
    · exact ⟨⟨true⟩, h⟩
    · exact ⟨⟨false⟩, h⟩
  let a (b : ULift.{u} Bool) : Sec M (O b) := match b with
    | ⟨true⟩ => s
    | ⟨false⟩ => 0
  obtain ⟨t, ht⟩ := glue_exists M O hO ⊤ (fun _ => homOfLE le_top) htop a
  exact ⟨whole M t, ht ⟨true⟩⟩

lemma qc_split {I : Type u} {M : Mods X} (p : SheafOfModules.free I ⟶ M)
    (s : M ⟶ SheafOfModules.free I) (hs : s ≫ p = 𝟙 M) : M.IsQuasicoherent := by
  let f := 𝟙 (SheafOfModules.free (R := X.ringCatSheaf) I) - p ≫ s
  have hf : f ≫ p = 0 := by simp [f, Preadditive.sub_comp, Category.assoc, hs]
  apply (SheafOfModules.presentationOfIsCokernelFree f p hf ?_).isQuasicoherent
  refine Cofork.IsColimit.mk _ (fun c => s ≫ c.π) ?_ ?_
  · intro c
    have hc := CokernelCofork.condition c
    change f ≫ c.π = 0 at hc
    simp only [f, Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at hc
    exact (Category.assoc _ _ _).symm.trans hc.symm
  · intro c m hm
    change p ≫ m = c.π at hm
    rw [← hm, ← Category.assoc, hs]
    exact (Category.id_comp (show M ⟶ c.pt from m)).symm

lemma qc_union {I : Type u} (V : I → X.Opens) (hd : Pairwise (Disjoint on V))
    (hc : ∀ i, IsClopen (V i : Set X)) : (FM (⨆ i, V i)).IsQuasicoherent := by
  classical
  let W := ⨆ i, V i
  let j (i : I) : V i ⟶ W := homOfLE (le_iSup V i)
  let M := FM W
  let F : Mods X := SheafOfModules.free I
  let m : Sec M W := fact W M (𝟙 M)
  choose t ht using fun i => extend_exists M (V i) (hc i) (M.val.map (j i).op m)
  let p : F ⟶ M := (SheafOfModules.freeHomEquiv M).symm t
  let a (i : I) : Sec F (V i) := (SheafOfModules.freeSection i).val (op (V i))
  obtain ⟨b, hb⟩ := glue_exists F V hd W j le_rfl a
  let s : M ⟶ F := (fact W F).symm b
  apply qc_split p s
  apply (fact W M).injective
  rw [fact_comp, Equiv.apply_symm_apply]
  apply (sh M).eq_of_locally_eq' V W j le_rfl
  intro i
  change M.val.map (j i).op (p.val.app (op W) b) = M.val.map (j i).op m
  rw [← PresheafOfModules.naturality_apply, hb]
  have hp := SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection (M := M) t i
  exact (congrArg (fun q : M.sections => q.val (op (V i))) hp).trans (ht i)

noncomputable abbrev TestR := CommRingCat.of (ULift.{u} ℕ → ULift.{u} (ZMod 2))
noncomputable abbrev TestX := Spec TestR.{u}
noncomputable abbrev delta (n : ULift.{u} ℕ) : TestR.{u} := fun k => if k = n then 1 else 0
noncomputable abbrev U (n : ULift.{u} ℕ) : TestX.{u}.Opens := PrimeSpectrum.basicOpen (delta n)

lemma u_disj : Pairwise (Disjoint on U.{u}) := by
  intro i j h
  change Disjoint (U i) (U j)
  apply disjoint_iff.mpr
  change PrimeSpectrum.basicOpen (delta i) ⊓ PrimeSpectrum.basicOpen (delta j) = ⊥
  rw [← PrimeSpectrum.basicOpen_mul]
  have hz : delta i * delta j = 0 := by
    funext k
    change delta i k * delta j k = 0
    by_cases hi : k = i
    · simp [delta, hi, h]
    · simp [delta, hi]
  rw [hz, PrimeSpectrum.basicOpen_zero]

lemma mem_u (n : ULift.{u} ℕ) : ∃ x, x ∈ U n := by
  let x := PrimeSpectrum.comap (Pi.evalRingHom (fun _ : ULift.{u} ℕ => ULift.{u} (ZMod 2)) n) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (ULift.{u} (ZMod 2)))
  refine ⟨x, ?_⟩
  change ¬ (Pi.evalRingHom (fun _ : ULift.{u} ℕ => ULift.{u} (ZMod 2)) n) (delta n) ∈ (⊥ : Ideal (ULift.{u} (ZMod 2)))
  simp [delta]

lemma cl_u (n : ULift.{u} ℕ) : IsClopen (U n : Set TestX.{u}) := by
  change IsClopen ((PrimeSpectrum.basicOpen (delta n) : Opens (PrimeSpectrum TestR.{u})) : Set (PrimeSpectrum TestR.{u}))
  refine ⟨?_, (PrimeSpectrum.basicOpen (delta n)).isOpen⟩
  have hz : delta n * (1 - delta n) = 0 := by
    funext k
    change delta n k * (1 - delta n k) = 0
    by_cases hi : k = n <;> simp [delta, hi]
  have he : (↑(PrimeSpectrum.basicOpen (delta n)) : Set (PrimeSpectrum TestR.{u}))ᶜ = ↑(PrimeSpectrum.basicOpen (1 - delta n)) := by
    ext x
    change (¬ ¬ delta n ∈ x.asIdeal) ↔ 1 - delta n ∉ x.asIdeal
    rw [not_not]
    constructor
    · intro hd hc
      have hh := x.asIdeal.add_mem hd hc
      rw [add_sub_cancel] at hh
      exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hh isUnit_one)
    · intro hd
      have hh : delta n * (1 - delta n) ∈ x.asIdeal := hz ▸ x.asIdeal.zero_mem
      exact (x.isPrime.mem_or_mem hh).resolve_right hd
  have ho : IsOpen ((↑(PrimeSpectrum.basicOpen (delta n)) : Set (PrimeSpectrum TestR.{u}))ᶜ) := by
    rw [he]
    exact (PrimeSpectrum.basicOpen (1 - delta n)).isOpen
  have hclosed := ho.isClosed_compl
  rw [compl_compl] at hclosed
  exact hclosed

lemma compact_test (h : IsCompact (⋃ n, (U n : Set TestX.{u}))) : False := by
  have hf := h.elim_finite_subcover (fun n => (U n : Set TestX.{u})) (fun n => (U n).isOpen) le_rfl
  obtain ⟨s, hs⟩ := hf
  obtain ⟨n, -, hn⟩ := (Set.infinite_univ : (Set.univ : Set (ULift.{u} ℕ)).Infinite).exists_notMem_finset s
  obtain ⟨x, hx⟩ := mem_u n
  have hx' := hs (Set.mem_iUnion.mpr ⟨n, hx⟩)
  simp only [Set.mem_iUnion] at hx'
  obtain ⟨j, hj, hjx⟩ := hx'
  have hnj : n ≠ j := fun e => hn (e.symm ▸ hj)
  have hd : U n ⊓ U j = ⊥ := disjoint_iff.mp (u_disj hnj)
  have hm : x ∈ U n ⊓ U j := ⟨hx,hjx⟩
  rw [hd] at hm
  exact hm
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263722.main) := by
  intro h
  have hW : ¬ IsClosed ((⨆ n, OMA.U n) : (OMA.TestX).Opens).1 := by
    intro hc
    apply OMA.compact_test
    rw [← Opens.coe_iSup]
    exact hc.isCompact
  exact OMA.not_loc _ hW (h _ _ (OMA.qc_union OMA.U OMA.u_disj OMA.cl_u))