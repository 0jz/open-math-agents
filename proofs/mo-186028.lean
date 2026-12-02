import OMAStatements.S_mo_186028

open Filter Topology RegularWreathProduct
open scoped Classical commutatorElement
universe u v
namespace Mo186028

structure FinHom (G : ProfiniteGrp.{u}) where
  D : ProfiniteGrp.{u}
  fin : Finite D
  disc : DiscreteTopology D
  f : G →ₜ* D
instance {G : ProfiniteGrp.{u}} (q : FinHom G) : Finite q.D := q.fin
instance {G : ProfiniteGrp.{u}} (q : FinHom G) : DiscreteTopology q.D := q.disc
abbrev FinHom.ker {G : ProfiniteGrp.{u}} (q : FinHom G) := q.f.toMonoidHom.ker
noncomputable def FinHom.prod {G : ProfiniteGrp.{u}} (q r : FinHom G) : FinHom G :=
  ⟨ProfiniteGrp.of (q.D × r.D), inferInstance, inferInstance,
    ⟨q.f.toMonoidHom.prod r.f.toMonoidHom, q.f.continuous.prodMk r.f.continuous⟩⟩
lemma ker_prod_l {G : ProfiniteGrp.{u}} (q r : FinHom G) : (q.prod r).ker ≤ q.ker :=
  fun _ h => congrArg Prod.fst h
lemma ker_prod_r {G : ProfiniteGrp.{u}} (q r : FinHom G) : (q.prod r).ker ≤ r.ker :=
  fun _ h => congrArg Prod.snd h
noncomputable def trivialHom (G : ProfiniteGrp.{u}) : FinHom G :=
  ⟨ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (PUnit.{u+1})), (show Finite PUnit.{u+1} from inferInstance), ⟨rfl⟩, 1⟩
lemma sep {G : ProfiniteGrp.{u}} {N : Subgroup G} [N.Normal] (hN : IsClosed (N : Set G)) (x : G) (hx : x ∉ N) :
    ∃ q : FinHom G, N ≤ q.ker ∧ q.f x ≠ 1 := by
  let V : Set G := (fun y => x * y) ⁻¹' (N : Set G)ᶜ
  have hV : IsOpen V := hN.isOpen_compl.preimage (continuous_const.mul continuous_id)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV (by simpa [V] using hx)
  let R : Subgroup G := N ⊔ U.toSubgroup
  have hR : IsOpen (R : Set G) := Subgroup.isOpen_mono (show U.toSubgroup ≤ R from le_sup_right) U.toOpenSubgroup.isOpen'
  letI : R.Normal := inferInstanceAs (N ⊔ U.toSubgroup).Normal
  have hxR : x ∉ R := by
    intro hh
    obtain ⟨n, hn, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hh
    have hh' := hU (U.inv_mem hy)
    change (n*y) * y⁻¹ ∉ N at hh'
    exact hh' (by simpa using hn)
  letI : DiscreteTopology (G ⧸ R) := QuotientGroup.discreteTopology hR
  letI : Finite (G ⧸ R) := finite_of_compact_of_discrete
  let q : FinHom G := ⟨ProfiniteGrp.of (G ⧸ R), inferInstanceAs (Finite (G ⧸ R)),
    inferInstanceAs (DiscreteTopology (G ⧸ R)), ⟨QuotientGroup.mk' R, QuotientGroup.continuous_mk⟩⟩
  have hker := QuotientGroup.ker_mk' R
  refine ⟨q, ?_, ?_⟩
  · change N ≤ (QuotientGroup.mk' R).ker
    exact hker.symm ▸ le_sup_left
  · exact fun h => hxR (hker ▸ (show x ∈ (QuotientGroup.mk' R).ker from h))
lemma dense_extend_range {G : ProfiniteGrp.{u}} (g : ℕ → G)
    (hg : (Subgroup.closure (Set.range g)).topologicalClosure = ⊤)
    {U : Set G} (hu : IsClosed U) (hs : (↑(Subgroup.closure (Set.range g)) : Set G) ⊆ U) (x : G) : x ∈ U := by
  apply closure_minimal hs hu
  change x ∈ (Subgroup.closure (Set.range g)).topologicalClosure
  rw [hg]; trivial
lemma extension (F G : ProfiniteGrp.{u}) (gen : ℕ → F)
    (hgen : (Subgroup.closure (Set.range gen)).topologicalClosure = ⊤)
    (hfin : ∀ (q : FinHom G) (a : ℕ → q.D), (∀ᶠ k in cofinite, a k = 1) →
      ∃ f : F →ₜ* q.D, ∀ k, f (gen k) = a k)
    (a : ℕ → G) (ha : Tendsto a cofinite (𝓝 1)) : ∃ f : F →ₜ* G, ∀ k, f (gen k) = a k := by
  let L := (Subgroup.closure (Set.range fun k => (gen k,a k))).topologicalClosure
  have hl : IsClosed (L : Set (F × G)) := Subgroup.isClosed_topologicalClosure _
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hl.isCompact
  let fst : L →ₜ* F := ⟨(MonoidHom.fst F G).comp L.subtype, continuous_fst.comp continuous_subtype_val⟩
  let snd : L →ₜ* G := ⟨(MonoidHom.snd F G).comp L.subtype, continuous_snd.comp continuous_subtype_val⟩
  let g (k : ℕ) : L := ⟨(gen k, a k), Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨k,rfl⟩)⟩
  have surj : Function.Surjective fst := by
    have hs : Subgroup.closure (Set.range gen) ≤ fst.toMonoidHom.range :=
      (Subgroup.closure_le _).mpr (by rintro _ ⟨k,rfl⟩; exact ⟨g k,rfl⟩)
    exact dense_extend_range gen hgen fst.continuous.isClosedMap.isClosed_range (fun _ h => hs h)
  have inj : Function.Injective fst := by
    apply (MonoidHom.ker_eq_bot_iff (f := fst.toMonoidHom)).mp
    refine le_antisymm (fun z hz => Subgroup.mem_bot.mpr ?_) bot_le
    have hz' : fst z = 1 := hz
    have hz'' : snd z = 1 := by
      by_contra h
      obtain ⟨q, _, hq⟩ := sep (N := ⊥) (by simpa using (isClosed_singleton : IsClosed ({1} : Set G))) (snd z) (by simpa using h)
      have ht : Tendsto q.f (𝓝 (1 : G)) (𝓝 (q.f 1)) := q.f.continuous.continuousAt
      have hqa : Tendsto (q.f ∘ a) cofinite (𝓝 1) := by simpa using ht.comp ha
      have hq1 : ∀ᶠ k in cofinite, q.f (a k) = 1 := hqa (IsOpen.mem_nhds (isOpen_discrete _ : IsOpen ({1} : Set q.D)) rfl)
      obtain ⟨r, hr⟩ := hfin q _ hq1
      let r' := r.toMonoidHom.comp (MonoidHom.fst F G)
      let q' := q.f.toMonoidHom.comp (MonoidHom.snd F G)
      have hsub : Subgroup.closure (Set.range fun k => (gen k,a k)) ≤ MonoidHom.eqLocus r' q' :=
        (Subgroup.closure_le _).mpr (by rintro _ ⟨k,rfl⟩; exact hr k)
      have ht := closure_minimal (fun _ hh => hsub hh) (isClosed_eq (r.continuous.comp continuous_fst) (q.f.continuous.comp continuous_snd))
      have heq : r (fst z) = q.f (snd z) := ht z.property
      rw [hz', map_one] at heq
      exact hq heq.symm
    exact Subtype.ext (Prod.ext hz' hz'')
  let e := MulEquiv.ofBijective fst.toMonoidHom ⟨inj,surj⟩
  have he : Continuous e.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) fst.continuous
  refine ⟨⟨snd.toMonoidHom.comp e.symm.toMonoidHom, snd.continuous.comp he⟩, ?_⟩
  intro k
  change snd (e.symm (gen k)) = a k
  have : e.symm (gen k) = g k := e.symm_apply_eq.mpr rfl
  rw [this]; rfl

abbrev Idx := Σ n : ℕ, List (Equiv.Perm (Fin n))
abbrev Coor (i : Idx) := ULift.{u} (Equiv.Perm (Fin i.1))
instance (n : ℕ) : TopologicalSpace (ULift.{u} (Equiv.Perm (Fin n))) := ⊥
instance (n : ℕ) : DiscreteTopology (ULift.{u} (Equiv.Perm (Fin n))) := ⟨rfl⟩
noncomputable def raw (k : ℕ) : ∀ i : Idx, Coor i := fun i => ⟨i.2[k]?.getD 1⟩
noncomputable abbrev ambient : ProfiniteGrp.{u} := ProfiniteGrp.of (∀ i : Idx, Coor i)
noncomputable abbrev sub : ClosedSubgroup (∀ i : Idx, Coor.{u} i) := ⟨(Subgroup.closure (Set.range raw)).topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩
noncomputable abbrev F : ProfiniteGrp.{u} := ProfiniteGrp.ofClosedSubgroup (G := ambient) sub
noncomputable def gen (k : ℕ) : F.{u} := ⟨raw k, Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨k,rfl⟩)⟩
noncomputable def coord (i : Idx) : F.{u} →ₜ* Coor.{u} i where
  toFun x := x.val i
  map_mul' _ _ := rfl
  map_one' := rfl
  continuous_toFun := (continuous_apply i).comp continuous_subtype_val
noncomputable def cquot (i : Idx) : FinHom F.{u} := ⟨ProfiniteGrp.of (Coor i), inferInstance, inferInstance, coord i⟩
lemma get_raw (n m k : ℕ) (f : Fin m → Equiv.Perm (Fin n)) (hk : k < m) : (raw.{u} k ⟨n, List.ofFn f⟩).down = f ⟨k,hk⟩ := by
  change ((List.ofFn f)[k]?).getD 1 = _
  rw [List.getElem?_eq_getElem (by simpa using hk), List.getElem_ofFn]; rfl
lemma gen_tendsto : Tendsto gen.{u} cofinite (𝓝 1) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_nhds_of_eventually_eq
  have h : ∀ᶠ k : ℕ in cofinite, i.2.length ≤ k := eventually_cofinite.2 (by simpa [not_le] using Set.finite_lt_nat i.2.length)
  apply h.mono
  intro k hk
  change (⟨(i.2[k]?).getD 1⟩ : Coor i) = 1
  rw [List.getElem?_eq_none hk]; rfl
lemma gen_dense : (Subgroup.closure (Set.range gen.{u})).topologicalClosure = ⊤ := by
  apply top_unique
  intro x _
  change x ∈ closure (Subgroup.closure (Set.range gen.{u})).carrier
  refine @closure_subtype (∀ i : Idx, Coor.{u} i) _ (· ∈ sub.toSubgroup) x _ |>.2 ?_
  let j : F.{u} →* (∀ i : Idx, Coor.{u} i) := {toFun := fun x => x.val, map_mul' := fun _ _ => rfl, map_one' := rfl}
  have h : (Subgroup.closure (Set.range gen.{u})).map j = Subgroup.closure (Set.range raw.{u}) := by
    rw [MonoidHom.map_closure]
    congr 1
    ext y
    constructor
    · rintro ⟨_,⟨k,rfl⟩,rfl⟩
      exact ⟨k,rfl⟩
    · rintro ⟨k,rfl⟩
      exact ⟨gen k,⟨k,rfl⟩,rfl⟩
  change x.val ∈ closure ((Subgroup.closure (Set.range gen.{u})).map j).carrier
  rw [h]; exact x.property
lemma ext_gen {G : Type v} [Group G] [TopologicalSpace G] [T2Space G]
    {f g : F.{u} →ₜ* G} (h : ∀ k, f (gen k) = g (gen k)) : f = g := by
  have hs : Subgroup.closure (Set.range gen.{u}) ≤ MonoidHom.eqLocus f.toMonoidHom g.toMonoidHom :=
    (Subgroup.closure_le _).2 (by rintro _ ⟨k,rfl⟩; exact h k)
  ext x
  exact dense_extend_range gen gen_dense (isClosed_eq f.continuous g.continuous) (fun _ hh => hs hh) x
lemma finite_extend {D : Type v} [Group D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    (a : ℕ → D) (ha : ∀ᶠ k in cofinite, a k = 1) : ∃ f : F.{u} →ₜ* D, ∀ k, f (gen k) = a k := by
  have emb : ∃ e : D →* ULift.{u} (Equiv.Perm (Fin (Nat.card D))), Function.Injective e := by
    letI := Fintype.ofFinite D
    let E : D ≃ Fin (Nat.card D) := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
    let e : D →* Equiv.Perm (Fin (Nat.card D)) := (Equiv.permCongrHom E).toMonoidHom.comp (MulAction.toPermHom D D)
    refine ⟨{toFun := fun d => ⟨e d⟩, map_mul' := fun x y => congrArg ULift.up (map_mul e x y), map_one' := congrArg ULift.up (map_one e)}, ?_⟩
    intro x y h
    have h' : MulAction.toPermHom D D x = MulAction.toPermHom D D y := (Equiv.permCongrHom E).injective (congrArg ULift.down h)
    simpa using DFunLike.congr_fun h' (1 : D)
  obtain ⟨e, he⟩ := emb
  obtain ⟨m, hm⟩ : ∃ m, ∀ k ≥ m, a k = 1 := by
    rwa [Nat.cofinite_eq_atTop, eventually_atTop] at ha
  let i : Idx := ⟨Nat.card D, List.ofFn fun k : Fin m => (e (a k)).down⟩
  have hi (k : ℕ) : coord i (gen k) = e (a k) := by
    apply ULift.ext
    by_cases hk : k < m
    · exact get_raw _ _ _ _ hk
    · change ((List.ofFn (fun k : Fin m => (e (a k)).down))[k]?).getD 1 = _
      rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hk), hm k (Nat.le_of_not_gt hk), map_one]; rfl
  have hmem (x : F.{u}) : coord i x ∈ e.range := by
    have hs : Subgroup.closure (Set.range gen.{u}) ≤ e.range.comap (coord i).toMonoidHom :=
      (Subgroup.closure_le _).2 (by rintro _ ⟨k,rfl⟩; exact ⟨a k, (hi k).symm⟩)
    exact dense_extend_range gen gen_dense (IsClosed.preimage (coord i).continuous (isClosed_discrete (e.range : Set (Coor i)))) (fun _ h => hs h) x
  let g := (e.ofInjective he).symm.toMonoidHom.comp ((coord i).toMonoidHom.codRestrict e.range hmem)
  have hg : Continuous g := (continuous_of_discreteTopology (f := fun z : e.range => (e.ofInjective he).symm z)).comp ((coord i).continuous.subtype_mk hmem)
  refine ⟨⟨g, hg⟩, ?_⟩
  intro k
  change (e.ofInjective he).symm ⟨coord i (gen k), hmem _⟩ = a k
  exact (e.ofInjective he).symm_apply_eq.mpr (Subtype.ext (hi k))
lemma noncomm_gen (a b : ℕ) (h : a ≠ b) : gen.{u} a * gen b ≠ gen b * gen a := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let f : Fin (max a b + 1) → Equiv.Perm (Fin 3) := fun k => if k.val = a then s else t
  let i : Idx := ⟨3,List.ofFn f⟩
  have ha : (coord i (gen a)).down = s := by
    change (raw a ⟨3,List.ofFn f⟩).down = s
    rw [get_raw _ _ _ _ (Nat.lt_succ_of_le (le_max_left a b))]; simp [f]
  have hb : (coord i (gen b)).down = t := by
    change (raw b ⟨3,List.ofFn f⟩).down = t
    rw [get_raw _ _ _ _ (Nat.lt_succ_of_le (le_max_right a b))]; simp [f,Ne.symm h]
  intro he
  have e := congrArg (coord i) he
  rw [map_mul, map_mul] at e
  have e' : (coord i (gen a)).down * (coord i (gen b)).down =
    (coord i (gen b)).down * (coord i (gen a)).down := congrArg ULift.down e
  rw [ha,hb] at e'
  exact (show ¬ (s*t) 0 = (t*s) 0 by decide) (DFunLike.congr_fun e' 0)
lemma tendsto_cofinite_of_inj {α : Type u} {β : Type v} (e : α → β) (he : Function.Injective e) : Tendsto e cofinite cofinite := by
  intro s hs
  exact eventually_cofinite.2 ((eventually_cofinite.1 hs).preimage he.injOn)
lemma free_F : OMA.S_mo_186028.IsFreeProfinite F.{u} := by
  have hi : Function.Injective gen.{u} := by
    intro a b h
    by_contra hn
    exact noncomm_gen a b hn (by rw [h])
  let e := Equiv.ofInjective gen.{u} hi
  have he (b : Set.range gen.{u}) : gen (e.symm b) = b.val := congrArg Subtype.val (e.apply_symm_apply b)
  have ht : (fun b : Set.range gen.{u} => b.val) = gen ∘ e.symm := funext (fun b => (he b).symm)
  refine ⟨Set.range gen.{u}, ?_,gen_dense, ?_, ?_⟩
  · rintro ⟨k,hk⟩
    exact noncomm_gen k (k+1) (by omega) (by rw [hk, one_mul,mul_one])
  · rw [ht]
    exact gen_tendsto.comp (tendsto_cofinite_of_inj _ e.symm.injective)
  · intro G f hf
    obtain ⟨g,hg⟩ := extension F G gen gen_dense (fun _ a ha => finite_extend a ha) (f ∘ e) (hf.comp (tendsto_cofinite_of_inj _ e.injective))
    have hge (b : Set.range gen.{u}) : g b.val = f b := by
      simpa only [Function.comp_apply,he,e.apply_symm_apply] using hg (e.symm b)
    refine ⟨g,hge,?_⟩
    intro r hr
    exact ext_gen (fun k => (hr (e k)).trans (hg k).symm)

lemma order_pow_remove {D : Type v} [Group D] [Finite D] (x : D) {p n : ℕ} (hp : p.Prime)
    (hn : (orderOf x).factorization p ≤ n) : ¬ p ∣ orderOf (x ^ p ^ n) := by
  let a := orderOf x
  let m := a / p ^ a.factorization p
  have hm : orderOf (x ^ p ^ n) ∣ m := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul]
    apply orderOf_dvd_iff_pow_eq_one.mp
    have h : p ^ a.factorization p ∣ p ^ n := pow_dvd_pow p hn
    change a ∣ p ^ n * m
    calc
      a = p ^ a.factorization p * m := (Nat.ordProj_mul_ordCompl_eq_self a p).symm
      _ ∣ p ^ n * m := Nat.mul_dvd_mul_right h m
  have hc : p.Coprime m := Nat.coprime_ordCompl hp (orderOf_pos x).ne'
  exact fun h => (hp.coprime_iff_not_dvd.mp hc) (h.trans hm)
lemma order_pow_preserve {D : Type v} [Group D] (x : D) {p m : ℕ} (hp : p.Prime)
    (hm : ¬ p ∣ m) (hx : p ∣ orderOf x) : p ∣ orderOf (x ^ m) := by
  have h : orderOf x ∣ m * orderOf (x ^ m) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, pow_orderOf_eq_one]
  exact (hp.dvd_mul.mp (hx.trans h)).resolve_left hm
lemma order_pow_nondiv {D : Type v} [Group D] (x : D) (m p : ℕ) (h : ¬ p ∣ orderOf x) : ¬ p ∣ orderOf (x ^ m) := by
  intro h'
  apply h (h'.trans _)
  apply orderOf_dvd_of_pow_eq_one
  rw [← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
def PFree {G : ProfiniteGrp.{u}} (p : ℕ) (N : Subgroup G) (x : G) : Prop :=
  ∀ q : FinHom G, N ≤ q.ker → ¬ p ∣ orderOf (q.f x)
lemma pfree_closed {G : ProfiniteGrp.{u}} (p : ℕ) (N : Subgroup G) : IsClosed {x : G | PFree p N x} := by
  have h : {x : G | PFree p N x} = ⋂ q : {q : FinHom G // N ≤ q.ker},
      q.val.f ⁻¹' {y | ¬ p ∣ orderOf y} := by ext x; simp [PFree]
  rw [h]
  exact isClosed_iInter fun q => IsClosed.preimage q.val.f.continuous (isClosed_discrete _)
lemma p_remove {G : ProfiniteGrp.{u}} (x : G) {p : ℕ} (hp : p.Prime) :
    ∃ y : G, ∀ q : FinHom G, (∃ n : ℕ, q.f y = (q.f x) ^ p ^ n) ∧ ¬ p ∣ orderOf (q.f y) := by
  let C (q : FinHom G) : Set G := q.f ⁻¹' {z | (∃ n : ℕ, z = (q.f x) ^ p ^ n) ∧ ¬ p ∣ orderOf z}
  have hc (q : FinHom G) : IsClosed (C q) := IsClosed.preimage q.f.continuous (isClosed_discrete _)
  have hh (s : Finset (FinHom G)) : (⋂ q ∈ s, C q).Nonempty := by
    let f (q : FinHom G) := (orderOf (q.f x)).factorization p
    let n := s.sup f
    refine ⟨x ^ p ^ n, Set.mem_iInter.mpr (fun q => Set.mem_iInter.mpr (fun hq => ?_))⟩
    change (∃ k : ℕ, q.f (x ^ p ^ n) = _ ) ∧ _
    rw [map_pow]
    exact ⟨⟨n,rfl⟩, order_pow_remove _ hp (Finset.le_sup (f := f) hq)⟩
  obtain ⟨y, hy⟩ := CompactSpace.iInter_nonempty hc hh
  exact ⟨y, fun q => Set.mem_iInter.mp hy q⟩
lemma p_extract {G : ProfiniteGrp.{u}} (x : G) {N : Subgroup G} [N.Normal] (hN : IsClosed (N : Set G))
    {p : ℕ} (hp : p.Prime) (hx : PFree p N x) (q : FinHom G) (hq : p ∣ orderOf (q.f x)) :
    ∃ y ∈ (Subgroup.zpowers x).topologicalClosure, y ∈ N ∧ q.f y ≠ 1 := by
  let C := ((Subgroup.zpowers x).topologicalClosure : Set G) ∩ q.f ⁻¹' {z | z ≠ 1}
  have hC : IsClosed C := (Subgroup.isClosed_topologicalClosure _).inter
    (IsClosed.preimage q.f.continuous (isClosed_discrete _))
  let D (r : {r : FinHom G // N ≤ r.ker}) : Set G := C ∩ r.val.f ⁻¹' {1}
  have hD (r : _) : IsClosed (D r) := hC.inter (isClosed_singleton.preimage r.val.f.continuous)
  have hh (s : Finset {r : FinHom G // N ≤ r.ker}) : (⋂ r ∈ s, D r).Nonempty := by
    let m := ∏ r ∈ s, orderOf (r.val.f x)
    have hm : ¬ p ∣ m := by
      change ¬ p ∣ ∏ r ∈ s, orderOf (r.val.f x)
      induction s using Finset.induction_on with
      | empty => simpa using hp.not_dvd_one
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, hp.dvd_mul]
        exact not_or.mpr ⟨hx a.val a.property, ih⟩
    refine ⟨x ^ m, Set.mem_iInter.mpr (fun r => Set.mem_iInter.mpr (fun hr => ?_))⟩
    have hx' : x ∈ (Subgroup.zpowers x).topologicalClosure := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)
    refine ⟨⟨Subgroup.pow_mem _ hx' _, ?_⟩, ?_⟩
    · change q.f (x ^ m) ≠ 1
      rw [map_pow]
      intro h
      have h' := order_pow_preserve (q.f x) hp hm hq
      rw [h, orderOf_one] at h'
      exact hp.not_dvd_one h'
    · change r.val.f (x ^ m) = 1
      rw [map_pow]
      exact orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_prod_of_mem _ hr)
  obtain ⟨y,hy⟩ := CompactSpace.iInter_nonempty hD hh
  have hz : N ≤ (trivialHom G).ker := fun _ _ => rfl
  have hy' := (Set.mem_iInter.mp hy ⟨trivialHom G,hz⟩).1
  refine ⟨y,hy'.1, ?_,hy'.2⟩
  by_contra hn
  obtain ⟨r,hr,hyne⟩ := sep hN y hn
  exact hyne (Set.mem_iInter.mp hy ⟨r,hr⟩).2

abbrev Detected {G : ProfiniteGrp.{u}} (q : FinHom G) := {N : Subgroup G // N.Normal ∧ IsClosed (N : Set G) ∧ ¬ N ≤ q.ker}
def cut {G : ProfiniteGrp.{u}} (q : FinHom G) : Subgroup G := ⨅ N : Detected q, N.val
lemma cut_le {G : ProfiniteGrp.{u}} (q : FinHom G) {N : Subgroup G} (hn : N.Normal) (hc : IsClosed (N : Set G)) (hd : ¬ N ≤ q.ker) : cut q ≤ N :=
  iInf_le _ (⟨N,hn,hc,hd⟩ : Detected q)
lemma cut_anti {G : ProfiniteGrp.{u}} {q r : FinHom G} (h : r.ker ≤ q.ker) : cut r ≤ cut q := by
  apply le_iInf
  intro N
  exact cut_le r N.property.1 N.property.2.1 (fun hn => N.property.2.2 (hn.trans h))
lemma cut_closed {G : ProfiniteGrp.{u}} (q : FinHom G) : IsClosed (cut q : Set G) := by
  change IsClosed (↑(⨅ N : Detected q, N.val) : Set G)
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter (fun N => N.property.2.1)
instance {G : ProfiniteGrp.{u}} (q : FinHom G) : (cut q).Normal := by
  constructor
  intro x hx g
  apply Subgroup.mem_iInf.mpr
  intro N
  exact N.property.1.conj_mem _ (Subgroup.mem_iInf.mp hx N) _
lemma ker_closed {G : ProfiniteGrp.{u}} (q : FinHom G) : IsClosed (q.ker : Set G) := isClosed_singleton.preimage q.f.continuous
lemma cut_sub {G : ProfiniteGrp.{u}} (q : FinHom G) (hqs : Function.Surjective q.f)
    (K : Subgroup q.D) (hK : ∀ L : Subgroup q.D, L.Normal → L ≠ ⊥ → K ≤ L)
    (hcomm : ⁅K,K⁆ ≠ ⊥) : K ≤ (cut q).map q.f.toMonoidHom := by
  have img (N : Detected q) : K ≤ N.val.map q.f.toMonoidHom := by
    apply hK _ (N.property.1.map _ hqs)
    intro h
    exact N.property.2.2 ((Subgroup.map_le_iff_le_comap).mp h.le)
  have dir (N M : Detected q) : ∃ R : Detected q, R.val ≤ N.val ∧ R.val ≤ M.val := by
    letI : N.val.Normal := N.property.1
    letI : M.val.Normal := M.property.1
    refine ⟨⟨N.val ⊓ M.val, inferInstance, N.property.2.1.inter M.property.2.1, ?_⟩, inf_le_left, inf_le_right⟩
    intro h
    apply hcomm (le_antisymm _ bot_le)
    calc
      ⁅K,K⁆ ≤ ⁅N.val.map q.f.toMonoidHom,M.val.map q.f.toMonoidHom⁆ := Subgroup.commutator_mono (img N) (img M)
      _ = ⁅N.val,M.val⁆.map q.f.toMonoidHom := (Subgroup.map_commutator _ _ _).symm
      _ ≤ (N.val ⊓ M.val).map q.f.toMonoidHom := Subgroup.map_mono (Subgroup.commutator_le_inf _ _)
      _ ≤ ⊥ := (Subgroup.map_le_iff_le_comap).mpr h
  let N : Detected q := ⟨⊤, inferInstance, isClosed_univ, by
    intro h
    apply hcomm
    have hh : K = ⊥ := by
      apply le_antisymm _ bot_le
      intro z hz
      obtain ⟨x,rfl⟩ := hqs z
      exact Subgroup.mem_bot.mpr (h (Subgroup.mem_top x))
    simp [hh]⟩
  letI : Nonempty (Detected q) := ⟨N⟩
  intro z hz
  let C (N : Detected q) : Set G := ↑N.val ∩ q.f ⁻¹' {z}
  have hc (N : Detected q) : IsClosed (C N) := N.property.2.1.inter (isClosed_singleton.preimage q.f.continuous)
  have hn (N : Detected q) : (C N).Nonempty := by
    obtain ⟨x,hx,he⟩ := img N hz
    exact ⟨x,hx,he⟩
  have hd : Directed (· ⊇ ·) C := by
    intro N M
    obtain ⟨R,hR1,hR2⟩ := dir N M
    exact ⟨R, fun _ h => ⟨hR1 h.1,h.2⟩,fun _ h => ⟨hR2 h.1,h.2⟩⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hd hn (fun N => (hc N).isCompact) hc
  exact ⟨x, Subgroup.mem_iInf.mpr (fun M => (Set.mem_iInter.mp hx M).1), (Set.mem_iInter.mp hx N).2⟩

noncomputable def base {D : Type u} {Q : Type v} [Group D] [Group Q] : (Q → D) →* (D ≀ᵣ Q) where
  toFun a := ⟨a,1⟩
  map_one' := rfl
  map_mul' a b := RegularWreathProduct.ext (by funext i; simp [RegularWreathProduct.mul_left, Pi.mul_apply]) (by simp)
lemma base_range {D : Type u} {Q : Type v} [Group D] [Group Q] : (base (D:=D) (Q:=Q)).range = rightHom.ker := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩; rfl
  · intro hx
    exact ⟨x.left, RegularWreathProduct.ext rfl (show 1 = x.right from hx.symm)⟩
lemma noncommute_of_ne_one {D : Type u} [Group D] [IsSimpleGroup D] (hc : ¬ IsMulCommutative D)
    (a : D) (ha : a ≠ 1) : ∃ b : D, ¬ Commute a b := by
  by_contra! h
  apply ha
  have hz : Subgroup.center D = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_right (by
    intro h
    apply hc
    exact ⟨⟨fun x y => Subgroup.mem_center_iff.mp (h.symm ▸ Subgroup.mem_top y) x⟩⟩)
  have hz' : a ∈ Subgroup.center D := Subgroup.mem_center_iff.mpr (fun b => (h b).symm.eq)
  rwa [hz, Subgroup.mem_bot] at hz'
lemma wr_mul_apply {D : Type u} {Q : Type v} [Group D] [Group Q] (x y : D ≀ᵣ Q) (i : Q) :
    (x*y).left i = x.left i * y.left (x.right⁻¹ * i) := rfl
lemma simple_wr {D : Type u} {Q : Type v} [Group D] [Group Q] [Finite Q] [IsSimpleGroup D]
    (hc : ¬ IsMulCommutative D) (L : Subgroup (D ≀ᵣ Q)) [L.Normal] (hL : L ≠ ⊥) : rightHom.ker ≤ L := by
  letI := Fintype.ofFinite Q
  obtain ⟨x, hx, hx1⟩ : ∃ x ∈ L, x ≠ 1 := by simpa [Subgroup.eq_bot_iff_forall] using hL
  have comm_in (a b : D ≀ᵣ Q) (ha : a ∈ L) : ⁅a,b⁆ ∈ L := by
    have hh := L.mul_mem ha (Subgroup.Normal.conj_mem inferInstance a⁻¹ (L.inv_mem ha) b)
    simpa [commutatorElement_def, mul_assoc] using hh
  obtain ⟨y, hy, hyr, hy1⟩ : ∃ y ∈ L, y.right = 1 ∧ y ≠ 1 := by
    by_cases h : x.right = 1
    · exact ⟨x,hx,h,hx1⟩
    obtain ⟨s, hs⟩ := exists_ne (1 : D)
    let a : D ≀ᵣ Q := base (Pi.mulSingle 1 s)
    have ha : a.right = 1 := rfl
    refine ⟨⁅x,a⁆, comm_in x a hx, by simp [commutatorElement_def,ha], ?_⟩
    intro hh
    have e := congrArg (fun w : D ≀ᵣ Q => w.left 1) (commutatorElement_eq_one_iff_mul_comm.mp hh)
    have h' : x.right⁻¹ ≠ 1 := by simpa using h
    have he : x.left 1 = s * x.left 1 := by
      simpa [wr_mul_apply, a, base, Pi.mulSingle, h'] using e
    exact hs (mul_right_cancel (by simpa using he.symm : s * x.left 1 = 1 * x.left 1))
  obtain ⟨j, hj⟩ : ∃ j, y.left j ≠ 1 := by
    by_contra! hh
    exact hy1 (RegularWreathProduct.ext (funext hh) hyr)
  obtain ⟨s, hs⟩ := noncommute_of_ne_one hc _ hj
  let w (i : Q) : D →* (D ≀ᵣ Q) := base.comp (MonoidHom.mulSingle (fun _ : Q => D) i)
  have hw (i : Q) (d : D) : w i d = ⟨Pi.mulSingle i d,1⟩ := rfl
  have wj : ∀ d : D, w j d ∈ L := by
    let K := L.comap (w j)
    letI : K.Normal := Subgroup.Normal.comap inferInstance _
    have he : ⁅y,w j s⁆ = w j ⁅y.left j,s⁆ := by
      apply RegularWreathProduct.ext
      · funext i
        by_cases hi : i = j
        · subst i; simp [commutatorElement_def, hw, wr_mul_apply, hyr, Pi.inv_apply]
        · simp [commutatorElement_def, hw, wr_mul_apply, hyr, hi, Pi.inv_apply]
      · simp [commutatorElement_def, hw, hyr]
    have hmem : ⁅y.left j,s⁆ ∈ K := by
      change w j ⁅y.left j,s⁆ ∈ L
      rw [← he]; exact comm_in y _ hy
    have hn : K ≠ ⊥ := by
      intro h
      rw [h, Subgroup.mem_bot] at hmem
      exact hs (commutatorElement_eq_one_iff_commute.mp hmem)
    have ht : K = ⊤ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance).resolve_left hn
    intro d
    change d ∈ K
    rw [ht]; trivial
  have wi (i : Q) (d : D) : w i d ∈ L := by
    let q := i * j⁻¹
    have he : inl q * w j d * (inl q : D ≀ᵣ Q)⁻¹ = w i d := by
      apply RegularWreathProduct.ext
      · funext k
        have h : q⁻¹ * k = j ↔ k = i := by rw [inv_mul_eq_iff_eq_mul]; simp [q]
        simp [wr_mul_apply, hw, Pi.mulSingle_apply, h]
      · simp [hw]
    rw [← he]
    exact Subgroup.Normal.conj_mem inferInstance _ (wj d) _
  rw [← base_range]
  rintro _ ⟨a,rfl⟩
  exact Subgroup.pi_mem_of_mulSingle_mem (H := L.comap base) (x := a) (fun i => wi i (a i))
lemma alt_data {α : Type u} [Fintype α] [DecidableEq α] {p : ℕ} (hc : Nat.card α = p) (hp : p.Prime) (h5 : 5 ≤ p) :
    (∃ s : alternatingGroup α, orderOf s = p) ∧ ¬ IsMulCommutative (alternatingGroup α) := by
  letI : Nontrivial α := (Finite.one_lt_card_iff_nontrivial).mp (by omega)
  letI : Fact p.Prime := ⟨hp⟩
  letI : IsSimpleGroup (alternatingGroup α) := alternatingGroup.isSimpleGroup (by omega)
  have he : 2 * Nat.card (alternatingGroup α) = p.factorial := by
    rw [two_mul_nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hc]
  have hd : p ∣ Nat.card (alternatingGroup α) := by
    have h : p ∣ 2 * Nat.card (alternatingGroup α) := he.symm ▸ Nat.dvd_factorial hp.pos (le_refl p)
    exact (hp.dvd_mul.mp h).resolve_left (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
  constructor
  · exact exists_prime_orderOf_dvd_card p (by simpa [Nat.card_eq_fintype_card] using hd)
  · intro ha
    let gg : Group (alternatingGroup α) := inferInstance
    letI : CommGroup (alternatingGroup α) := {toGroup := gg, mul_comm := ha.is_comm.comm}
    have hprime : (Nat.card (alternatingGroup α)).Prime := IsSimpleGroup.prime_card
    have h1 : p = Nat.card (alternatingGroup α) := (Nat.dvd_prime hprime).mp hd |>.resolve_left hp.ne_one
    have h4 : 4 ∣ p.factorial := (by decide : 4 ∣ (4:ℕ).factorial).trans (Nat.factorial_dvd_factorial (by omega))
    obtain ⟨k,hk⟩ := h4
    have h2 : 2 ∣ p := ⟨k, by omega⟩
    have := (Nat.dvd_prime hp).mp h2
    omega
lemma wr_comm_nontrivial {D : Type u} {Q : Type v} [Group D] [Group Q] (hc : ¬ IsMulCommutative D) :
    ⁅(rightHom (D:=D) (Q:=Q)).ker,(rightHom (D:=D) (Q:=Q)).ker⁆ ≠ ⊥ := by
  intro h
  apply hc
  refine ⟨⟨fun a b => ?_⟩⟩
  let x : D ≀ᵣ Q := base fun _ => a
  let y : D ≀ᵣ Q := base fun _ => b
  have hxy := Subgroup.commutator_mem_commutator (show x ∈ rightHom.ker from rfl) (show y ∈ rightHom.ker from rfl)
  rw [h, Subgroup.mem_bot] at hxy
  have he := congrArg (fun w : D ≀ᵣ Q => w.left 1) (commutatorElement_eq_one_iff_mul_comm.mp hxy)
  simpa [wr_mul_apply,x,y,base] using he
lemma wr_prime_lift {D : Type u} {Q : Type v} [Group D] [Group Q] {p : ℕ}
    (s : D) (hs : orderOf s = p) (q : Q) : ∃ t : D ≀ᵣ Q, rightHom t = q ∧ p ∣ orderOf t := by
  let e : D × Q →* (D ≀ᵣ Q) := {toFun := fun z => ⟨fun _ => z.1, z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl}
  have he : Function.Injective e := fun x y h => Prod.ext (congrArg (fun w : D ≀ᵣ Q => w.left 1) h) (congrArg RegularWreathProduct.right h)
  refine ⟨e (s,q), rfl, ?_⟩
  rw [orderOf_injective e he, ← hs]
  exact orderOf_map_dvd (MonoidHom.fst D Q) (s,q)
instance (D : Type u) (Q : Type v) : TopologicalSpace (D ≀ᵣ Q) := ⊥
instance (D : Type u) (Q : Type v) : DiscreteTopology (D ≀ᵣ Q) := ⟨rfl⟩
lemma lift_wr (r : FinHom F.{u}) (hs : Function.Surjective r.f) (S : Type u) [Group S] [Finite S] :
    ∃ f : F.{u} →ₜ* (S ≀ᵣ r.D), Function.Surjective f ∧ ∀ x, rightHom (f x) = r.f x := by
  have ht0 : Tendsto r.f (𝓝 (1 : F.{u})) (𝓝 (r.f 1)) := r.f.continuous.continuousAt
  have ht : Tendsto (r.f ∘ gen) cofinite (𝓝 1) := by simpa using ht0.comp gen_tendsto
  have ht' : ∀ᶠ k in cofinite, r.f (gen k) = 1 := ht (IsOpen.mem_nhds (isOpen_discrete _ : IsOpen ({1} : Set r.D)) rfl)
  rw [Nat.cofinite_eq_atTop, eventually_atTop] at ht'
  obtain ⟨m,hm⟩ := ht'
  letI := Fintype.ofFinite (r.D → S)
  let E := Fintype.equivFin (r.D → S)
  let a (k : ℕ) : S ≀ᵣ r.D := if k < m then inl (r.f (gen k)) else
    if hk : k-m < Fintype.card (r.D → S) then base (E.symm ⟨k-m,hk⟩) else 1
  have ha : ∀ᶠ k in cofinite, a k = 1 := by
    rw [Nat.cofinite_eq_atTop, eventually_atTop]
    refine ⟨m + Fintype.card (r.D → S), fun k hk => ?_⟩
    simp [a, show ¬ k < m by omega, show ¬ k-m < Fintype.card (r.D → S) by omega]
  obtain ⟨g,hg⟩ := finite_extend a ha
  let π : (S ≀ᵣ r.D) →ₜ* r.D := ⟨rightHom, continuous_of_discreteTopology⟩
  have hπ : π.comp g = r.f := by
    apply ext_gen
    intro k
    change rightHom (g (gen k)) = r.f (gen k)
    rw [hg]
    by_cases h : k < m
    · simp [a,h]
    · rw [hm k (Nat.le_of_not_gt h)]
      simp only [a,h, if_false]
      split <;> rfl
  have hproj (x : F.{u}) : rightHom (g x) = r.f x := DFunLike.congr_fun hπ x
  have hb (z : r.D → S) : ∃ x : F.{u}, g x = base z := by
    let k := m + (E z).val
    refine ⟨gen k, ?_⟩
    rw [hg]
    have hk : k-m = (E z).val := Nat.add_sub_cancel_left _ _
    simp [a, show ¬ k < m by dsimp [k]; omega, hk, (E z).isLt]
  refine ⟨g,?_,hproj⟩
  intro y
  obtain ⟨x,hx⟩ := hs y.right
  have hy : y * (g x)⁻¹ ∈ (base (D := S) (Q := r.D)).range := by
    rw [base_range, MonoidHom.mem_ker, map_mul, map_inv, hproj, hx]
    change y.right * y.right⁻¹ = 1
    exact mul_inv_cancel _
  obtain ⟨z,hz⟩ := hy
  obtain ⟨w,hw⟩ := hb z
  exact ⟨w*x, by rw [map_mul,hw,hz,inv_mul_cancel_right]⟩
structure Stage (p : ℕ) where
  q : FinHom F.{u}
  insert : ∀ x : F.{u}, ∃ a ∈ cut q, p ∣ orderOf (q.f (a*x))
lemma make_stage (r : FinHom F.{u}) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ s : Stage.{u} p, cut s.q ≤ r.ker ∧ s.q.ker ≤ r.ker := by
  let R := r.f.toMonoidHom.range
  let b : FinHom F.{u} := ⟨ProfiniteGrp.of R, inferInstance, inferInstance,
    ⟨r.f.toMonoidHom.codRestrict R (fun x => ⟨x,rfl⟩), r.f.continuous.subtype_mk _⟩⟩
  have hb : Function.Surjective b.f := by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩
  let A := ULift.{u} (Fin p)
  let S := alternatingGroup A
  have hcA : Nat.card A = p := by simp [A]
  letI : IsSimpleGroup S := alternatingGroup.isSimpleGroup (by omega)
  obtain ⟨⟨s,hs⟩,hc⟩ := alt_data hcA hp h5
  obtain ⟨g,hgs,hproj⟩ := lift_wr b hb S
  let q : FinHom F.{u} := ⟨ProfiniteGrp.of (S ≀ᵣ b.D), inferInstance, inferInstance,g⟩
  let K : Subgroup q.D := rightHom.ker
  have hK (L : Subgroup q.D) (hL : L.Normal) (hn : L ≠ ⊥) : K ≤ L := by
    let L' : Subgroup (S ≀ᵣ b.D) := L
    letI : L'.Normal := hL
    exact simple_wr hc L' hn
  have hcomm : ⁅K,K⁆ ≠ ⊥ := wr_comm_nontrivial (Q := b.D) hc
  have hcut := cut_sub q (show Function.Surjective q.f from hgs) K hK hcomm
  have hk : q.ker ≤ b.ker := by
    intro x hx
    have h := hproj x
    rw [show g x = 1 from hx, map_one] at h
    exact h.symm
  have hr : b.ker ≤ r.ker := fun _ h => congrArg Subtype.val h
  have hdetect : ¬ b.ker ≤ q.ker := by
    intro h
    apply hcomm
    have he : K = ⊥ := by
      apply le_antisymm _ bot_le
      intro y hy
      obtain ⟨x,rfl⟩ := (show Function.Surjective q.f from hgs) y
      have hx : x ∈ b.ker := (hproj x).symm.trans hy
      exact Subgroup.mem_bot.mpr (h hx)
    simp [he]
  refine ⟨⟨q,?_⟩,(cut_le q inferInstance (ker_closed b) hdetect).trans hr,hk.trans hr⟩
  intro x
  obtain ⟨t,ht,ht'⟩ := wr_prime_lift s hs (b.f x)
  have hy : t * (g x)⁻¹ ∈ K := by
    change rightHom (t * (g x)⁻¹) = 1
    rw [map_mul, map_inv,ht,hproj,mul_inv_cancel]
  obtain ⟨a,ha,he⟩ := hcut hy
  refine ⟨a,ha,?_⟩
  change p ∣ orderOf (g (a*x))
  rw [map_mul, show g a = _ from he, inv_mul_cancel_right]
  exact ht'

lemma find_x {G : ProfiniteGrp.{u}} (q : ℕ → FinHom G) (p : ℕ → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (M : ℕ → Subgroup G) (hM : Antitone M) (hker : ∀ j i, j < i → M i ≤ (q j).ker)
    (hinsert : ∀ i (x : G), ∃ a ∈ M i, p i ∣ orderOf ((q i).f (a*x))) :
    ∃ x : G, ∀ i, PFree (p i) (M i) x ∧ p i ∣ orderOf ((q i).f x) := by
  let C (i : ℕ) : Set G := {x | PFree (p i) (M i) x} ∩ (q i).f ⁻¹' {y | p i ∣ orderOf y}
  have hc (i : ℕ) : IsClosed (C i) := (pfree_closed _ _).inter (IsClosed.preimage (q i).f.continuous (isClosed_discrete _))
  have hn (n : ℕ) : ∃ x, ∀ j < n, x ∈ C j := by
    induction n with
    | zero => exact ⟨1, by omega⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨y,hy⟩ := p_remove x (hp n)
      obtain ⟨a,ha,ha'⟩ := hinsert n y
      have himage (r : FinHom G) (hr : M n ≤ r.ker) : r.f (a*y) = r.f y := by
        rw [map_mul, (show r.f a = 1 from hr ha), one_mul]
      refine ⟨a*y, fun j hj => ?_⟩
      change PFree (p j) (M j) (a*y) ∧ p j ∣ orderOf ((q j).f (a*y))
      by_cases he : j = n
      · subst j
        exact ⟨fun r hr => by rw [himage r hr]; exact (hy r).2, ha'⟩
      have hj' : j < n := by omega
      have hprev : PFree (p j) (M j) x ∧ p j ∣ orderOf ((q j).f x) := hx j hj'
      constructor
      · intro r hr
        obtain ⟨k,hk⟩ := (hy r).1
        rw [himage r ((hM hj'.le).trans hr), hk]
        exact order_pow_nondiv _ _ _ (hprev.1 r hr)
      · obtain ⟨k,hk⟩ := (hy (q j)).1
        rw [himage (q j) (hker j n hj'), hk]
        apply order_pow_preserve _ (hp j) _ hprev.2
        intro hd
        exact he (hinj ((Nat.dvd_prime (hp n)).mp ((hp j).dvd_of_dvd_pow hd) |>.resolve_left (hp j).ne_one))
  have hf (s : Finset ℕ) : (⋂ i ∈ s, C i).Nonempty := by
    obtain ⟨x,hx⟩ := hn (s.sup id + 1)
    exact ⟨x, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => hx i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  obtain ⟨x,hx⟩ := CompactSpace.iInter_nonempty hc hf
  exact ⟨x, fun i => Set.mem_iInter.mp hx i⟩
lemma ex_primes : ∃ p : ℕ → ℕ, (∀ i, (p i).Prime ∧ 5 ≤ p i) ∧ StrictMono p := by
  let f (n : ℕ) := (Nat.exists_infinite_primes (n + 1)).choose
  have hf (n : ℕ) : n < f n ∧ (f n).Prime := (Nat.exists_infinite_primes (n+1)).choose_spec
  let p : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 5 (fun _ m => f m)
  have hm : StrictMono p := strictMono_nat_of_lt_succ fun n => (hf (p n)).1
  refine ⟨p, ?_,hm⟩
  intro n
  constructor
  · cases n with
    | zero => decide
    | succ n => exact (hf (p n)).2
  · exact hm.monotone (Nat.zero_le n)
lemma cyclic_inf (x : F.{u}) : Infinite (F.{u} ⧸ (Subgroup.zpowers x).topologicalClosure) := by
  let H := (Subgroup.zpowers x).topologicalClosure
  apply not_finite_iff_infinite.mp
  intro h
  haveI : H.FiniteIndex := ⟨Nat.card_pos.ne'⟩
  have ho : IsOpen (H : Set F.{u}) := Subgroup.isOpen_of_isClosed_of_finiteIndex H (Subgroup.isClosed_topologicalClosure _)
  have ht : ∀ᶠ k in (atTop : Filter ℕ), gen.{u} k ∈ H := by
    rw [← Nat.cofinite_eq_atTop]
    exact gen_tendsto (ho.mem_nhds H.one_mem)
  obtain ⟨m,hm⟩ := eventually_atTop.mp ht
  have hc (a b : F.{u}) (ha : a ∈ H) (hb : b ∈ H) : a*b = b*a := by
    have ha' : a ∈ closure (↑(Subgroup.zpowers x) : Set F.{u}) := ha
    have hb' : b ∈ closure (↑(Subgroup.zpowers x) : Set F.{u}) := hb
    refine closure_minimal (s := (↑(Subgroup.zpowers x) : Set F.{u}))
      (t := {z | z*b = b*z}) ?_ (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) ha'
    intro y hy
    refine closure_minimal (s := (↑(Subgroup.zpowers x) : Set F.{u}))
      (t := {z | y*z = z*y}) ?_ (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) hb'
    intro z hz
    obtain ⟨i,rfl⟩ := hy
    obtain ⟨j,rfl⟩ := hz
    exact (Commute.refl x).zpow_zpow i j |>.eq
  exact noncomm_gen m (m+1) (by omega) (hc _ _ (hm _ (le_refl _)) (hm _ (Nat.le_succ _)))
lemma essentially_cyclic : ∃ x : F.{u}, ∀ N : Subgroup F.{u}, N.Normal → IsClosed (N : Set F.{u}) → N ≠ ⊥ →
    ∃ y ∈ (Subgroup.zpowers x).topologicalClosure, y ∈ N ∧ y ≠ 1 := by
  obtain ⟨p,hp,hpm⟩ := ex_primes
  haveI : Nonempty Idx := ⟨⟨0,[]⟩⟩
  obtain ⟨idx,hidx⟩ := exists_surjective_nat Idx
  let r (n : ℕ) := cquot.{u} (idx n)
  have step (n : ℕ) (f : FinHom F.{u}) : ∃ s : Stage.{u} (p n),
      cut s.q ≤ (f.prod (r n)).ker ∧ s.q.ker ≤ (f.prod (r n)).ker := make_stage _ (hp n).1 (hp n).2
  let S : (n : ℕ) → Stage.{u} (p n) := Nat.rec (motive := fun n => Stage.{u} (p n))
    (step 0 (trivialHom F)).choose (fun n prev => (step (n+1) prev.q).choose)
  let q (n : ℕ) := (S n).q
  have cov (n : ℕ) : (q n).ker ≤ (r n).ker := by
    cases n with
    | zero => exact (step 0 (trivialHom F)).choose_spec.2.trans (ker_prod_r _ _)
    | succ n => exact (step (n+1) (q n)).choose_spec.2.trans (ker_prod_r _ _)
  have down (n : ℕ) : (q (n+1)).ker ≤ (q n).ker := (step (n+1) (q n)).choose_spec.2.trans (ker_prod_l _ _)
  have kc : Antitone (fun n => (q n).ker) := antitone_nat_of_succ_le down
  have hc : Antitone (fun n => cut (q n)) := fun _ _ h => cut_anti (kc h)
  have hck (j i : ℕ) (h : j < i) : cut (q i) ≤ (q j).ker := by
    have hs : cut (q (j+1)) ≤ (q j).ker := (step (j+1) (q j)).choose_spec.1.trans (ker_prod_l _ _)
    exact (hc (Nat.succ_le_of_lt h)).trans hs
  obtain ⟨x,hx⟩ := find_x q p (fun n => (hp n).1) hpm.injective (fun n => cut (q n)) hc hck (fun n => (S n).insert)
  refine ⟨x,fun N hn hN hne => ?_⟩
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ N, z ≠ 1 := by simpa [Subgroup.eq_bot_iff_forall] using hne
  have hh : ∃ i : Idx, (cquot i).f z ≠ 1 := by
    by_contra! hs
    exact hz' (Subtype.ext (funext hs))
  obtain ⟨i,hi⟩ := hh
  obtain ⟨n,rfl⟩ := hidx i
  have hd : ¬ N ≤ (q n).ker := fun he => hi (cov n (he hz))
  obtain ⟨y,hy,hym,hy'⟩ := p_extract x (cut_closed (q n)) (hp n).1 (hx n).1 (q n) (hx n).2
  exact ⟨y,hy,cut_le (q n) hn hN hd hym,fun h => hy' (by rw [h,map_one])⟩
end Mo186028

open Mo186028

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186028.main) := by
  intro h
  obtain ⟨x,hx⟩ := essentially_cyclic
  let H := (Subgroup.zpowers x).topologicalClosure
  have hc : ¬ IsMulCommutative F := fun h => noncomm_gen 0 1 (by decide) (h.is_comm.comm _ _)
  have hf : ∃ s : Finset F, (Subgroup.closure (s : Set F)).topologicalClosure = H := by
    refine ⟨{x},?_⟩
    simp [H, Subgroup.zpowers_eq_closure]
  obtain ⟨N,hN,hn,hcl,he⟩ := h F free_F hc H (Subgroup.isClosed_topologicalClosure _) hf (cyclic_inf x)
  obtain ⟨y,hy,hyN,hy'⟩ := hx N hn hcl hN
  have hm : y ∈ N ⊓ H := ⟨hyN,hy⟩
  rw [he, Subgroup.mem_bot] at hm
  exact hy' hm
