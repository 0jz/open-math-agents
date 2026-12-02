import OMAStatements.S_mo_103213

open CategoryTheory TopologicalSpace Set Opposite TopCat
namespace OMA.S_mo_103213
universe u
abbrev Sh (T : TopCat.{u}) := T.Sheaf (Type u)
abbrev Pre (T : TopCat.{u}) := T.Presheaf (Type u)
abbrev J (T : TopCat.{u}) := Opens.grothendieckTopology T

lemma lupa {T Z : TopCat.{u}} (i : Z ⟶ T) (A : Pre T) (B : Sh Z)
    (f : A ⟶ (TopCat.Presheaf.pushforward (Type u) i).obj B.presheaf) (x : Z) :
  let a := TopCat.Presheaf.pullbackPushforwardAdjunction (Type u) i
  let k := (a.homEquiv A B.presheaf).symm f
  TopCat.Presheaf.stalkPullbackHom (Type u) i A x ≫ (TopCat.Presheaf.stalkFunctor (Type u) x).map k =
    (TopCat.Presheaf.stalkFunctor (Type u) (i x)).map f ≫ TopCat.Presheaf.stalkPushforward (Type u) i B.presheaf x := by
      let a := TopCat.Presheaf.pullbackPushforwardAdjunction (Type u) i
      let k := (a.homEquiv A B.presheaf).symm f
      change _ ≫ (TopCat.Presheaf.stalkFunctor (Type u) x).map k = _
      apply TopCat.Presheaf.stalk_hom_ext A
      intro U hx
      have eh : a.homEquiv A B.presheaf k = f := Equiv.apply_symm_apply _ _
      have eh' : (a.unit.app A).app (op U) ≫ k.app (op ((Opens.map i).obj U)) = f.app (op U) :=
        congrArg (fun a => a.app (op U)) eh
      erw [TopCat.Presheaf.germ_stalkPullbackHom_assoc (Type u) i A x U hx ((TopCat.Presheaf.stalkFunctor (Type u) x).map k),
        TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map i).obj U) x hx k,
        TopCat.Presheaf.stalkFunctor_map_germ_assoc U (i x) hx f (TopCat.Presheaf.stalkPushforward (Type u) i B.presheaf x),
        TopCat.Presheaf.stalkPushforward_germ (Type u) i B.presheaf U x hx,
        ← Category.assoc, eh']
      rfl

noncomputable def liftIso {T : TopCat.{u}} {A : Pre T} {B : Sh T} (f : A ⟶ B.presheaf)
    (hf : ∀ x : T, IsIso ((TopCat.Presheaf.stalkFunctor (Type u) x).map f)) :
    (presheafToSheaf (J T) (Type u)).obj A ≅ B := by
  let a := sheafificationAdjunction (J T) (Type u)
  let g := (a.homEquiv A B).symm f
  have h (x : T) : IsIso ((TopCat.Presheaf.stalkFunctor (Type u) x).map g.hom) := by
    let P := TopCat.Presheaf.stalkFunctor (Type u) x
    have h₁ : IsIso (P.map (a.unit.app A)) := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (Type u) A
    have h₂ : a.unit.app A ≫ g.hom = f := by
      change a.homEquiv A B g = f
      exact Equiv.apply_symm_apply _ _
    have h₃ : IsIso (P.map (a.unit.app A) ≫ P.map g.hom) := by rw [← P.map_comp, h₂]; exact hf x
    exact IsIso.of_isIso_comp_left (P.map (a.unit.app A)) (P.map g.hom)
  haveI : IsIso g := (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso g).2 h
  exact asIso g

noncomputable def pullIso {T Z : TopCat.{u}} (i : Z ⟶ T) (A : Sh T) (B : Sh Z)
    (f : A.presheaf ⟶ (TopCat.Presheaf.pushforward (Type u) i).obj B.presheaf)
    (hf : ∀ x : Z, IsIso ((TopCat.Presheaf.stalkFunctor (Type u) (i x)).map f ≫
      TopCat.Presheaf.stalkPushforward (Type u) i B.presheaf x)) :
    (TopCat.Sheaf.pullback (Type u) i).obj A ≅ B := by
  let a := TopCat.Presheaf.pullbackPushforwardAdjunction (Type u) i
  let k := (a.homEquiv A.presheaf B.presheaf).symm f
  refine (TopCat.Sheaf.pullbackIso (Type u) i).app A ≪≫ liftIso k ?_
  intro x
  let l := (TopCat.Presheaf.stalkPullbackIso (Type u) i A.presheaf x).hom
  have h₃ : IsIso (l ≫ (TopCat.Presheaf.stalkFunctor (Type u) x).map k) := by
    change IsIso (TopCat.Presheaf.stalkPullbackHom (Type u) i A.presheaf x ≫ _)
    rw [lupa i A.presheaf B f x]
    exact hf x
  exact IsIso.of_isIso_comp_left l ((TopCat.Presheaf.stalkFunctor (Type u) x).map k)

lemma sections_of_pull {T Z : TopCat.{u}} (i : Z ⟶ T) (A : Sh T) (B : Sh Z)
    (e : (TopCat.Sheaf.pullback (Type u) i).obj A ≅ B) (x : Z) (s : B.presheaf.stalk x) :
    ∃ V : Opens T, ∃ hx : i x ∈ V, ∃ t : B.presheaf.obj (op ((Opens.map i).obj V)),
      B.presheaf.germ ((Opens.map i).obj V) x hx t = s := by
  let Q := (TopCat.Presheaf.pullback (Type u) i).obj A.presheaf
  let iso : ((presheafToSheaf (J Z) (Type u)).obj Q).obj ≅ B.presheaf :=
    (TopCat.Sheaf.forget (Type u) Z).mapIso (((TopCat.Sheaf.pullbackIso (Type u) i).app A).symm ≪≫ e)
  let j : Q ⟶ B.presheaf := toSheafify (J Z) Q ≫ iso.hom
  let P := TopCat.Presheaf.stalkFunctor (Type u) x
  have h₁ : IsIso (P.map (toSheafify (J Z) Q)) := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (Type u) Q
  let l := TopCat.Presheaf.stalkPullbackIso (Type u) i A.presheaf x
  let e' := l ≪≫ @asIso _ _ _ _ (P.map (toSheafify (J Z) Q)) h₁ ≪≫ P.mapIso iso
  have he' : e'.hom = l.hom ≫ P.map j := by
    have eq := P.map_comp (toSheafify (J Z) Q) iso.hom
    change P.map j = _ at eq
    rw [eq]
    rfl
  obtain ⟨r,hr⟩ := e'.toEquiv.surjective s
  obtain ⟨V,hV,v,rfl⟩ := A.presheaf.exists_germ_eq r
  refine ⟨V,hV,j.app _ (((TopCat.Presheaf.pullbackPushforwardAdjunction (Type u) i).unit.app A.presheaf).app (op V) v),?_⟩
  have hnat := (TopCat.Presheaf.germ_stalkPullbackHom_assoc (Type u) i A.presheaf x V hV (P.map j)).trans
    (congrArg (fun h => ((TopCat.Presheaf.pullbackPushforwardAdjunction (Type u) i).unit.app A.presheaf).app (op V) ≫ h)
      (TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map i).obj V) x hV j))
  change e'.hom _ = _ at hr
  rw [he'] at hr
  change ((A.presheaf.germ V (i x) hV) ≫ TopCat.Presheaf.stalkPullbackHom (Type u) i A.presheaf x ≫ P.map j) v = _ at hr
  erw [hnat] at hr
  exact hr

abbrev LC {T : TopCat.{u}} (D : Type u) : TopCat.LocalPredicate (fun _ : T => D) :=
  (show TopCat.PrelocalPredicate (fun _ : T => D) from
    { pred := fun f => ∃ d, ∀ x, f x = d
      res := by
        intro U V i f h
        obtain ⟨d,hd⟩ := h
        exact ⟨d, fun x => hd ⟨x.val,i.le x.property⟩⟩ }).sheafify

noncomputable def constLC {T : TopCat.{u}} (D : Type u) :
    (Functor.const (Opens T)ᵒᵖ).obj D ⟶ (TopCat.subsheafToTypes (LC (T := T) D)).presheaf where
  app _ := TypeCat.ofHom fun d => ⟨fun _ => d, TopCat.PrelocalPredicate.sheafifyOf ⟨d,fun _ => rfl⟩⟩
  naturality _ _ _ := rfl

lemma LC_eval {T : TopCat.{u}} (D : Type u) (x : T) : Function.Bijective (TopCat.stalkToFiber (LC D) x) := by
  constructor
  · apply TopCat.stalkToFiber_injective
    intro U V f hf g hg heq
    obtain ⟨U',hxU,iU,d,hd⟩ := hf ⟨x,U.property⟩
    obtain ⟨V',hxV,iV,e,he⟩ := hg ⟨x,V.property⟩
    have hde : d = e := (hd ⟨x,hxU⟩).symm.trans (heq.trans (he ⟨x,hxV⟩))
    refine ⟨⟨U' ⊓ V',hxU,hxV⟩, (show U' ⊓ V' ⟶ U.val from Opens.infLELeft _ _ ≫ iU),
      (show U' ⊓ V' ⟶ V.val from Opens.infLERight _ _ ≫ iV), ?_⟩
    intro w
    exact (hd ⟨w.val,w.property.1⟩).trans (hde.trans (he ⟨w.val,w.property.2⟩).symm)
  · apply TopCat.stalkToFiber_surjective
    intro d
    exact ⟨⟨⊤,trivial⟩,fun _ => d,TopCat.PrelocalPredicate.sheafifyOf ⟨d,fun _ => rfl⟩,rfl⟩

noncomputable def constantIso {T : TopCat.{u}} (D : Type u) :
    (constantSheaf (J T) (Type u)).obj D ≅ TopCat.subsheafToTypes (LC D) := by
  apply liftIso (constLC D)
  intro x
  let P : Pre T := (Functor.const (Opens T)ᵒᵖ).obj D
  let g := (TopCat.Presheaf.stalkFunctor (Type u) x).map (constLC (T := T) D)
  have eq (U : Opens T) (hx : x ∈ U) (d : D) :
      TopCat.stalkToFiber (LC D) x (g (P.germ U x hx d)) = d := by
    dsimp only [g]
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx (constLC D) d, TopCat.stalkToFiber_germ]
    rfl
  apply (CategoryTheory.isIso_iff_bijective _).2
  constructor
  · intro a b hab
    obtain ⟨U,hU,d,rfl⟩ := P.exists_germ_eq a
    obtain ⟨V,hV,e,rfl⟩ := P.exists_germ_eq b
    have hde : d = e := (eq U hU d).symm.trans ((congrArg (fun t => TopCat.stalkToFiber (LC D) x t) hab).trans (eq V hV e))
    subst e
    exact (P.germ_res_apply (Opens.infLELeft U V) x ⟨hU,hV⟩ d).symm.trans
      (P.germ_res_apply (Opens.infLERight U V) x ⟨hU,hV⟩ d)
  · intro b
    let d := TopCat.stalkToFiber (LC D) x b
    refine ⟨P.germ ⊤ x trivial d, (LC_eval D x).1 ?_⟩
    exact eq ⊤ trivial d

inductive Base : Type u
  | lim
  | pt (n : ℕ)

instance : TopologicalSpace Base.{u} where
  IsOpen s := Base.lim ∈ s → ∃ N : ℕ, ∀ n ≥ N, Base.pt n ∈ s
  isOpen_univ := fun _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter := by
    rintro s t hs ht ⟨hp,hq⟩
    obtain ⟨N,hN⟩ := hs hp
    obtain ⟨M,hM⟩ := ht hq
    exact ⟨max N M, fun n hn => ⟨hN n (le_trans (le_max_left _ _) hn), hM n (le_trans (le_max_right _ _) hn)⟩⟩
  isOpen_sUnion := by
    rintro S hS ⟨s,hs,hp⟩
    obtain ⟨N,hN⟩ := hS s hs hp
    exact ⟨N,fun n hn => ⟨s,hs,hN n hn⟩⟩

lemma base_single (n : ℕ) : IsOpen ({Base.pt n} : Set Base.{u}) := by
  intro h
  cases h

lemma base_tail (N : ℕ) : IsOpen ({y : Base.{u} | ∀ n < N, y ≠ Base.pt n}) := by
  intro _
  refine ⟨N, fun n hn m hm e => ?_⟩
  cases e
  omega

inductive Branches : Type u
  | apex
  | bottom (y : Base.{u})
  | joint (y : Base.{u})

def Branches.openCond (s : Set Branches.{u}) : Prop :=
  IsOpen (Branches.bottom ⁻¹' s) ∧
  (∀ y, Branches.joint y ∈ s → Branches.apex ∈ s ∧ Branches.bottom y ∈ s)

instance : TopologicalSpace Branches.{u} where
  IsOpen := Branches.openCond
  isOpen_univ := ⟨isOpen_univ, fun _ _ => ⟨trivial, trivial⟩⟩
  isOpen_inter := by
    rintro s t ⟨hs,hb⟩ ⟨ht,hc⟩
    exact ⟨hs.inter ht, fun y h => ⟨⟨(hb y h.1).1,(hc y h.2).1⟩,⟨(hb y h.1).2,(hc y h.2).2⟩⟩⟩
  isOpen_sUnion := by
    intro S hS
    refine ⟨?_, ?_⟩
    · rw [Set.preimage_sUnion]
      exact isOpen_biUnion fun s hs => (hS s hs).1
    · rintro y ⟨s,hs,hy⟩
      exact ⟨⟨s,hs,((hS s hs).2 y hy).1⟩,⟨s,hs,((hS s hs).2 y hy).2⟩⟩

abbrev F := TopCat.of Branches.{u}
abbrev Y := TopCat.of Base.{u}
abbrev X := TopCat.of (F.{u} × Y.{u})
abbrev proj := productProjection F.{u} Y.{u}

lemma specA (y z : Base.{u}) : (Branches.apex,y) ⤳ (Branches.joint z,y) := by
  apply Specializes.prod _ specializes_rfl
  exact specializes_iff_forall_open.mpr fun U hU h => ((show Branches.openCond U from hU).2 z h).1

lemma specB (y z : Base.{u}) : (Branches.bottom z,y) ⤳ (Branches.joint z,y) := by
  apply Specializes.prod _ specializes_rfl
  exact specializes_iff_forall_open.mpr fun U hU h => ((show Branches.openCond U from hU).2 z h).2

lemma branch_path (y : Y.{u}) : IsPathConnected ((proj.{u} : X.{u} → Y.{u}) ⁻¹' {y}) := by
  let s : Set X.{u} := (proj.{u} : X.{u} → Y.{u}) ⁻¹' {y}
  have hmem (x : Branches.{u}) : (x,y) ∈ s := rfl
  refine ⟨(Branches.apex,y), hmem _, ?_⟩
  rintro ⟨x,z⟩ hz
  have he : z = y := hz
  subst z
  cases x with
  | apex => exact JoinedIn.refl (hmem _)
  | bottom w => exact ((specA y w).joinedIn (hmem _) (hmem _)).trans ((specB y w).joinedIn (hmem _) (hmem _)).symm
  | joint w => exact (specA y w).joinedIn (hmem _) (hmem _)

def good : Set X.{u} := {p | ∀ n, p.2 = Base.pt n → p.1 ≠ Branches.joint (Base.pt n)}

def lo (n : ℕ) : Set Branches.{u} := {Branches.bottom (Base.pt n)}
def hi (n : ℕ) : Set Branches.{u} := {x | x ≠ Branches.bottom (Base.pt n) ∧ x ≠ Branches.joint (Base.pt n)}

lemma lo_open (n : ℕ) : IsOpen (lo.{u} n) := by
  constructor
  · have e : Branches.bottom ⁻¹' lo.{u} n = {Base.pt n} := by ext y; simp [lo]
    rw [e]
    exact base_single n
  · intro y h
    change Branches.joint y = Branches.bottom (Base.pt n) at h
    cases h

lemma hi_open (n : ℕ) : IsOpen (hi.{u} n) := by
  constructor
  · intro _
    refine ⟨n+1, fun m hm => ?_⟩
    change Branches.bottom (Base.pt m) ≠ Branches.bottom (Base.pt n) ∧ _
    have : m ≠ n := by omega
    simp [this]
  · intro y h
    change Branches.joint y ≠ Branches.bottom (Base.pt n) ∧ Branches.joint y ≠ Branches.joint (Base.pt n) at h
    exact ⟨by simp [hi], by simpa [hi] using h.2⟩

def small (x : Branches.{u}) : Set Branches.{u} := {z | ∀ y, z = Branches.joint y → z = x}

lemma small_open (x : Branches.{u}) : IsOpen (small x) := by
  constructor
  · have e : Branches.bottom ⁻¹' small x = univ := by ext y; simp [small]
    rw [e]
    exact isOpen_univ
  · simp [small]

lemma rect (n : ℕ) (x : Branches.{u}) (hx : x ≠ Branches.joint (Base.pt n)) :
    ∃ U : Set Branches.{u}, IsOpen U ∧ x ∈ U ∧
      (∀ z ∈ U, (z = Branches.bottom (Base.pt n) ↔ x = Branches.bottom (Base.pt n)) ∧
        z ≠ Branches.joint (Base.pt n)) := by
  by_cases he : x = Branches.bottom (Base.pt n)
  · refine ⟨lo n,lo_open n,he,?_⟩
    intro z hz
    have ez : z = Branches.bottom (Base.pt n) := hz
    simp [ez,he]
  · exact ⟨hi n,hi_open n,⟨he,hx⟩,fun z hz => ⟨iff_of_false hz.1 he,hz.2⟩⟩

lemma good_open : IsOpen good.{u} := by
  apply isOpen_prod_iff.mpr
  intro x y hp
  cases y with
  | pt n =>
    obtain ⟨U,hU,hx,h⟩ := rect n x (hp n rfl)
    refine ⟨U, {Base.pt n}, hU, base_single n, hx, rfl, ?_⟩
    intro q hq m hm
    have e : q.2 = Base.pt n := hq.2
    have em : m = n := Base.pt.inj (hm.symm.trans e)
    subst m
    exact (h _ hq.1).2
  | lim =>
    clear hp
    let N : ℕ := match x with | Branches.joint (Base.pt k) => k+1 | _ => 0
    refine ⟨small x, {y | ∀ n < N, y ≠ Base.pt n}, small_open x, base_tail N,
      fun _ _ => rfl, by simp, ?_⟩
    intro q hq m h he
    have hx : q.1 = x := hq.1 _ he
    have hx' : x = Branches.joint (Base.pt m) := hx.symm.trans he
    have hn : m < N := by
      dsimp only [N]
      rw [hx']
      exact Nat.lt_succ_self m
    exact hq.2 m hn h

abbrev Bits : Type u := ULift Bool

noncomputable def tag (p : X.{u}) : Bits.{u} :=
  ⟨match p.2 with
  | Base.lim => false
  | Base.pt n => @decide (p.1 = Branches.bottom (Base.pt n)) (Classical.propDecidable _)⟩

lemma tag_lim (p : X.{u}) (h : p.2 = Base.lim) : tag p = ⟨false⟩ := by simp [tag,h]

lemma tag_pt (p q : X.{u}) (n : ℕ) (hp : p.2 = Base.pt n) (hq : q.2 = Base.pt n)
    (e : (q.1 = Branches.bottom (Base.pt n)) ↔ (p.1 = Branches.bottom (Base.pt n))) : tag q = tag p := by
  simp [tag,hp,hq,e]

def chart : TopCat.PrelocalPredicate (fun _ : X.{u} => Bits.{u}) where
  pred {U} f := ((U : Set X.{u}) ⊆ good ∧ ∀ x, f x = tag x.val) ∨
    ∃ (n : ℕ) (b : Bits.{u}), ∀ x, x.val.2 = Base.pt n ∧ f x = b
  res i f h := by
    rcases h with ⟨hU,hf⟩ | ⟨n,b,hf⟩
    · exact Or.inl ⟨fun _ hx => hU (i.le hx), fun x => hf ⟨x.val,i.le x.property⟩⟩
    · exact Or.inr ⟨n,b,fun x => hf ⟨x.val,i.le x.property⟩⟩

abbrev S := TopCat.subsheafToTypes chart.{u}.sheafify

noncomputable def model (p : X.{u}) (b : Bits.{u}) (q : X.{u}) : Bits.{u} :=
  match p.2 with | Base.lim => tag q | Base.pt _ => b

lemma chart_model {U : Opens X.{u}} (f : S.{u}.presheaf.obj (op U)) (p : U) :
    ∃ (V : Opens X.{u}) (_ : p.val ∈ V) (i : V ≤ U),
      ∀ q : V, f.val ⟨q.val,i q.property⟩ = model p.val (f.val p) q.val := by
  obtain ⟨W,hW,i,hw⟩ := f.property p
  rcases hw with ⟨hg,ht⟩ | ⟨n,b,hb⟩
  · have ht' (q : W) : f.val ⟨q.val,i.le q.property⟩ = tag q.val := ht q
    have hP : f.val p = tag p.val := ht' ⟨p.val,hW⟩
    cases e : p.val.2 with
    | lim => exact ⟨W,hW,i.le,fun q => (ht' q).trans (by simp only [model,e])⟩
    | pt n =>
      obtain ⟨D,hD,hp,hD'⟩ := rect n p.val.1 (hg hW n e)
      let V : Opens X.{u} := ⟨D ×ˢ {Base.pt n}, hD.prod (base_single n)⟩
      have hV : p.val ∈ V := ⟨hp,e⟩
      refine ⟨W ⊓ V,⟨hW,hV⟩,le_trans inf_le_left i.le,?_⟩
      intro q
      have hq : q.val.2 = Base.pt n := q.property.2.2
      exact (ht' ⟨q.val,q.property.1⟩).trans ((tag_pt _ _ n e hq (hD' _ q.property.2.1).1).trans (by simpa only [model,e] using hP.symm))
  · have he : p.val.2 = Base.pt n := (hb ⟨p.val,hW⟩).1
    have hp : f.val p = b := (hb ⟨p.val,hW⟩).2
    refine ⟨W,hW,i.le,?_⟩
    intro q
    exact (hb q).2.trans (by simpa only [model,he] using hp.symm)

lemma chart_inj (p : X.{u}) : Function.Injective (TopCat.stalkToFiber chart.{u}.sheafify p) := by
  apply TopCat.stalkToFiber_injective
  intro U V f hf g hg he
  obtain ⟨A,hA,iA,ha⟩ := chart_model ⟨f,hf⟩ ⟨p,U.property⟩
  obtain ⟨B,hB,iB,hb⟩ := chart_model ⟨g,hg⟩ ⟨p,V.property⟩
  refine ⟨⟨A ⊓ B,hA,hB⟩,(show A ⊓ B ⟶ U.val from homOfLE (le_trans inf_le_left iA)),
    (show A ⊓ B ⟶ V.val from homOfLE (le_trans inf_le_right iB)),?_⟩
  intro z
  exact (ha ⟨z.val,z.property.1⟩).trans ((congrArg (fun b => model p b z.val) he).trans (hb ⟨z.val,z.property.2⟩).symm)

lemma chart_has (p : X.{u}) (b : Bits.{u}) (hb : p.2 = Base.lim → b = ⟨false⟩) :
    ∃ (U : Opens X.{u}) (hp : p ∈ U) (f : S.{u}.presheaf.obj (op U)), f.val ⟨p,hp⟩ = b := by
  cases e : p.2 with
  | lim =>
    let U : Opens X.{u} := ⟨good,good_open⟩
    have hp : p ∈ U := fun n hn => by rw [e] at hn; cases hn
    refine ⟨U,hp,⟨fun q => tag q.val,TopCat.PrelocalPredicate.sheafifyOf (Or.inl ⟨Subset.rfl,fun _ => rfl⟩)⟩,?_⟩
    exact (tag_lim p e).trans (hb e).symm
  | pt n =>
    let U : Opens X.{u} := ⟨Prod.snd ⁻¹' {Base.pt n}, (base_single n).preimage continuous_snd⟩
    exact ⟨U,e,⟨fun _ => b,TopCat.PrelocalPredicate.sheafifyOf (Or.inr ⟨n,b,fun q => ⟨q.property,rfl⟩⟩)⟩,rfl⟩

lemma chart_lim {U : Opens X.{u}} (f : S.{u}.presheaf.obj (op U)) (p : U) (hp : p.val.2 = Base.lim) :
    f.val p = ⟨false⟩ := by
  obtain ⟨V,hV,_,h⟩ := chart_model f p
  exact (h ⟨p.val,hV⟩).trans (by simpa only [model,hp] using tag_lim p.val hp)

lemma model_fiber (p q : X.{u}) (b : Bits.{u}) (hb : p.2 = Base.lim → b = ⟨false⟩)
    (e : q.2 = p.2) : model p b q = b := by
  cases hp : p.2 with
  | pt n => simp only [model,hp]
  | lim => exact (show model p b q = ⟨false⟩ from by simpa only [model,hp] using tag_lim q (e.trans hp)).trans (hb hp).symm

abbrev Fiber (y : Y.{u}) := TopCat.of ↥((proj.{u} : X.{u} → Y.{u}) ⁻¹' {y})
abbrev inc (y : Y.{u}) : Fiber y ⟶ X.{u} := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
abbrev Lab (y : Y.{u}) := {b : Bits.{u} // y = Base.lim → b = ⟨false⟩}
abbrev LSh (y : Y.{u}) : Sh (Fiber y) := TopCat.subsheafToTypes (LC (Lab y))

lemma inc_snd (y : Y.{u}) (z : Fiber y) : (inc y z).2 = y := z.property

def evalRes (y : Y.{u}) {U : Opens X.{u}} (f : S.{u}.presheaf.obj (op U)) (z : (Opens.map (inc y)).obj U) : Lab y :=
  ⟨f.val ⟨inc y z.val,z.property⟩, fun e => chart_lim f ⟨inc y z.val,z.property⟩ ((inc_snd y z.val).trans e)⟩

def rest (y : Y.{u}) : S.{u}.presheaf ⟶ (TopCat.Presheaf.pushforward (Type u) (inc y)).obj (LSh y).presheaf where
  app U := TypeCat.ofHom fun f => ⟨evalRes y f, by
    intro z
    let p : ↥(unop U : Opens X.{u}) := ⟨inc y z.val,z.property⟩
    obtain ⟨V,hV,hVU,hf⟩ := chart_model f p
    let W := (Opens.map (inc y)).obj V
    refine ⟨W,hV,(Opens.map (inc y)).map (homOfLE hVU),evalRes y f z,?_⟩
    intro q
    apply Subtype.ext
    change f.val ⟨inc y q.val,hVU q.property⟩ = f.val p
    refine (hf ⟨inc y q.val,q.property⟩).trans (model_fiber _ _ _ (chart_lim f p) ?_)
    exact (inc_snd y q.val).trans (inc_snd y z.val).symm⟩
  naturality _ _ _ := rfl

set_option maxHeartbeats 600000 in
noncomputable def restrictIso (y : Y.{u}) : (TopCat.Sheaf.pullback (Type u) (inc y)).obj S.{u} ≅ LSh y := by
  apply pullIso (inc y) S (LSh y) (rest y)
  intro x
  let m := (TopCat.Presheaf.stalkFunctor (Type u) (inc y x)).map (rest y) ≫
      TopCat.Presheaf.stalkPushforward (Type u) (inc y) (LSh y).presheaf x
  let a := TopCat.stalkToFiber chart.{u}.sheafify (inc y x)
  let b := TopCat.stalkToFiber (LC (Lab y)) x
  have eq (s : S.{u}.presheaf.stalk (inc y x)) : (b (m s)).val = a s := by
    obtain ⟨U,hU,t,rfl⟩ := S.{u}.presheaf.exists_germ_eq s
    change (b (TopCat.Presheaf.stalkPushforward (Type u) (inc y) (LSh y).presheaf x
      ((TopCat.Presheaf.stalkFunctor (Type u) (inc y x)).map (rest y) (S.{u}.presheaf.germ U _ hU t)))).val = _
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply U (inc y x) hU (rest y) t,
      TopCat.Presheaf.stalkPushforward_germ_apply (Type u) (inc y) (LSh y).presheaf U x hU]
    dsimp only [a,b]
    erw [TopCat.stalkToFiber_germ, TopCat.stalkToFiber_germ]
    rfl
  apply (CategoryTheory.isIso_iff_bijective m).2
  constructor
  · intro s t h
    exact chart_inj _ ((eq s).symm.trans ((congrArg (fun v => (b v).val) h).trans (eq t)))
  · intro t
    obtain ⟨U,hU,v,hv⟩ := chart_has (inc y x) (b t).val (fun h => (b t).property ((inc_snd y x).symm.trans h))
    let s := S.{u}.presheaf.germ U _ hU v
    refine ⟨s,(LC_eval (Lab y) x).1 (Subtype.ext ((eq s).trans ?_))⟩
    exact (TopCat.stalkToFiber_germ chart.{u}.sheafify U (inc y x) hU v).trans hv

lemma fiber_constant (y : Y.{u}) : (constantSheaf (J (Fiber y)) (Type u)).essImage
    ((TopCat.Sheaf.pullback (Type u) (inc y)).obj S.{u}) :=
  ⟨Lab y,⟨constantIso (Lab y) ≪≫ (restrictIso y).symm⟩⟩

lemma same_spec {U : Opens X.{u}} (f : S.{u}.presheaf.obj (op U)) {p q : U}
    (h : p.val ⤳ q.val) (e : p.val.2 = q.val.2) : f.val p = f.val q := by
  obtain ⟨V,hV,i,hf⟩ := chart_model f q
  have hp := specializes_iff_forall_open.mp h V V.isOpen hV
  exact (hf ⟨p.val,hp⟩).trans (model_fiber _ _ _ (chart_lim f q) e)

lemma no_section (U : Opens Y.{u}) (hU : Base.lim ∈ U) :
    IsEmpty (S.{u}.presheaf.obj (op ((Opens.map proj.{u}).obj U))) := by
  refine ⟨fun f => ?_⟩
  let p : (Opens.map proj.{u}).obj U := ⟨(Branches.bottom Base.lim,Base.lim),hU⟩
  obtain ⟨V,hV,i,hf⟩ := chart_model f p
  obtain ⟨D,E,hD,hE,hp,hE',he⟩ := isOpen_prod_iff.mp V.isOpen (Branches.bottom Base.lim) Base.lim hV
  obtain ⟨N,hN⟩ := (show Branches.openCond D from hD).1 hp
  obtain ⟨M,hM⟩ := hE hE'
  obtain ⟨K,hK⟩ := U.isOpen hU
  let n := max N (max M K)
  have hnN : N ≤ n := by dsimp [n]; omega
  have hnM : M ≤ n := by dsimp [n]; omega
  have hnK : K ≤ n := by dsimp [n]; omega
  let y : Base.{u} := Base.pt n
  have hy : y ∈ U := hK n hnK
  have ha : (Branches.bottom Base.lim,y) ∈ V := he ⟨hp,hM n hnM⟩
  have hb : (Branches.bottom y,y) ∈ V := he ⟨hN n hnN,hM n hnM⟩
  have e₁ : f.val ⟨(Branches.bottom Base.lim,y),hy⟩ = ⟨false⟩ :=
    (hf ⟨_,ha⟩).trans (by simp [p, model,tag,y])
  have e₂ : f.val ⟨(Branches.bottom y,y),hy⟩ = ⟨true⟩ :=
    (hf ⟨_,hb⟩).trans (by simp [p, model,tag,y])
  have eq (z : Base.{u}) : f.val ⟨(Branches.bottom z,y),hy⟩ = f.val ⟨(Branches.apex,y),hy⟩ :=
    (same_spec f (p := ⟨(Branches.bottom z,y),hy⟩) (q := ⟨(Branches.joint z,y),hy⟩) (specB y z) rfl).trans
      (same_spec f (p := ⟨(Branches.apex,y),hy⟩) (q := ⟨(Branches.joint z,y),hy⟩) (specA y z) rfl).symm
  have contra : (⟨false⟩ : Bits.{u}) = ⟨true⟩ := e₁.symm.trans ((eq Base.lim).trans ((eq y).symm.trans e₂))
  cases contra

lemma not_descend : ¬ (TopCat.Sheaf.pullback (Type u) proj.{u}).essImage S.{u} := by
  rintro ⟨A,⟨iso⟩⟩
  let p : X.{u} := (Branches.bottom Base.lim,Base.lim)
  obtain ⟨V,hV,v,_⟩ := chart_has p ⟨false⟩ (fun _ => rfl)
  obtain ⟨U,hU,t,_⟩ := sections_of_pull proj A S iso p (S.{u}.presheaf.germ V p hV v)
  exact (no_section U hU).false t

lemma counterPath : ¬ fiberwiseConstancySuffices (fun _ s => IsPathConnected s) proj.{u} := by
  intro h
  exact not_descend (h isOpenMap_snd (fun y => ⟨(Branches.apex,y),rfl⟩) branch_path S fiber_constant)

lemma counterConn : ¬ fiberwiseConstancySuffices (fun _ s => IsConnected s) proj.{u} := by
  intro h
  exact not_descend (h isOpenMap_snd (fun y => ⟨(Branches.apex,y),rfl⟩) (fun y => (branch_path y).isConnected) S fiber_constant)

end OMA.S_mo_103213

theorem OMA.solution : type_of% @OMA.S_mo_103213.main := by
  open OMA.S_mo_103213 in
  exact ⟨fun h => counterConn (h X Y proj),fun h => counterConn (h F Y),
    fun h => counterPath (h X Y proj),fun h => counterPath (h F Y)⟩
