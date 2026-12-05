import OMAStatements.S_mo_149138

open Set Filter Bundle Ordinal Topology
open scoped Bundle

namespace OMA.M149138

universe u
noncomputable abbrev w : Ordinal.{u} := Ordinal.omega 1
abbrev Row := Set.Iic (w : Ordinal.{u})
abbrev X := Option (ℕ × Shrink.{u} Row.{u})
noncomputable def pt (n : ℕ) (a : Row.{u}) : X.{u} := some (n, equivShrink Row a)
def idx (x : X) : ℕ := x.elim 0 Prod.fst

lemma cases_pt (x : X.{u}) : x = none ∨ ∃ (n : ℕ) (a : Row.{u}), x = pt n a := by
  rcases x with _ | ⟨n,a⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨n,(equivShrink Row).symm a,by simp [pt]⟩

@[simp] lemma pt_eq_pt {n m : ℕ} {a b : Row.{u}} : pt n a = pt m b ↔ n = m ∧ a = b := by
  simp [pt]
def tail (N : ℕ) : Set X := {x | x = none ∨ ∃ (n : ℕ) (a : Row), N ≤ n ∧ a < ⊤ ∧ x = pt n a}

lemma tail_anti {i j : ℕ} (h : i ≤ j) : (tail j : Set X.{u}) ⊆ tail i := by
  rintro x (rfl | ⟨n,a,hn,ha,rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨n,a,h.trans hn,ha,rfl⟩

instance : TopologicalSpace X.{u} where
  IsOpen s := (∀ n, IsOpen (pt n ⁻¹' s)) ∧ (none ∈ s → ∃ N, tail N ⊆ s)
  isOpen_univ := ⟨fun _ => isOpen_univ, fun _ => ⟨0, subset_univ _⟩⟩
  isOpen_inter s t hs ht := by
    refine ⟨fun n => (hs.1 n).inter (ht.1 n), fun h => ?_⟩
    obtain ⟨i, hi⟩ := hs.2 h.1
    obtain ⟨j, hj⟩ := ht.2 h.2
    exact ⟨max i j, fun _ hx => ⟨hi (tail_anti (le_max_left _ _) hx),
      hj (tail_anti (le_max_right _ _) hx)⟩⟩
  isOpen_sUnion S hS := by
    constructor
    · intro n
      rw [preimage_sUnion]
      exact isOpen_iUnion fun s => isOpen_iUnion fun hs => (hS s hs).1 n
    · rintro ⟨s,hs,h⟩
      obtain ⟨N,hN⟩ := (hS s hs).2 h
      exact ⟨N, hN.trans (subset_sUnion_of_mem hs)⟩

lemma pt_open (n : ℕ) : IsOpenEmbedding (pt n : Row.{u} → X.{u}) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_def.2 fun _ hs => hs.1 n
  · intro a b h
    exact (pt_eq_pt.mp h).2
  · intro s hs
    constructor
    · intro m
      by_cases h : m = n
      · subst m
        convert hs using 1
        ext a
        simp
      · convert isOpen_empty (X := Row.{u}) using 1
        ext a
        simp [Ne.symm h]
    · simp [pt]

@[simp] lemma pt_mem_tail {N n : ℕ} {a : Row.{u}} : pt n a ∈ tail N ↔ N ≤ n ∧ a < ⊤ := by
  constructor
  · rintro (h | ⟨j,b,hj,hb,h⟩)
    · cases h
    · obtain ⟨rfl,rfl⟩ := pt_eq_pt.mp h
      exact ⟨hj,hb⟩
  · exact fun h => Or.inr ⟨n,a,h.1,h.2,rfl⟩

lemma tail_open (N : ℕ) : IsOpen (tail N : Set X.{u}) := by
  constructor
  · intro n
    by_cases hn : N ≤ n
    · convert isOpen_Iio (a := (⊤ : Row.{u})) using 1
      ext a
      simp [hn]
    · convert isOpen_empty (X := Row.{u}) using 1
      ext a
      simp [hn]
  · exact fun _ => ⟨N, Subset.rfl⟩

lemma tail_nhds {s : Set X.{u}} (h : s ∈ 𝓝 none) : ∃ N, tail N ⊆ s := by
  obtain ⟨t, hts, ht, hm⟩ := mem_nhds_iff.1 h
  obtain ⟨N,hN⟩ := ht.2 hm
  exact ⟨N,hN.trans hts⟩

lemma row_more {a : Row.{u}} (ha : a < ⊤) : ∃ b : Row.{u}, a < b ∧ b < ⊤ := by
  have h : (a : Ordinal) < w := ha
  have hs := (Cardinal.isSuccLimit_omega 1).succ_lt h
  exact ⟨⟨Order.succ a.val, hs.le⟩,
    show a.val < Order.succ a.val from Order.lt_succ_of_not_isMax (not_isMax _), hs⟩

instance : Nontrivial Row.{u} := by
  have h : (0 : Ordinal.{u}) < w := (Cardinal.isSuccLimit_omega 1).bot_lt
  exact ⟨⟨⟨0,h.le⟩, ⊤, ne_of_lt (show (⟨0,h.le⟩ : Row.{u}) < ⊤ from h)⟩⟩

lemma row_closed (n : ℕ) : IsClopen (range (pt n : Row.{u} → X.{u})) := by
  refine ⟨?_, (pt_open n).isOpen_range⟩
  constructor
  constructor
  · intro m
    by_cases h : m = n
    · subst m
      convert isOpen_empty (X := Row.{u}) using 1
      ext a
      simp
    · convert isOpen_univ (X := Row.{u}) using 1
      ext a
      simp [Ne.symm h]
  · intro _
    refine ⟨n+1, ?_⟩
    rintro _ (rfl | ⟨m,a,hm,ha,rfl⟩)
    · simp [pt]
    · have h : n ≠ m := by omega
      simp [h]

instance : T2Space X.{u} := by
  constructor
  intro x y hxy
  rcases cases_pt x with rfl | ⟨n,a,rfl⟩ <;> rcases cases_pt y with rfl | ⟨m,b,rfl⟩
  · exact (hxy rfl).elim
  · have h : none ∈ (range (pt m : Row.{u} → X.{u}))ᶜ := by simp [pt]
    exact ⟨_, _, (row_closed m).1.isOpen_compl, (row_closed m).2, h, mem_range_self b, disjoint_compl_left⟩
  · have h : none ∈ (range (pt n : Row.{u} → X.{u}))ᶜ := by simp [pt]
    exact ⟨_, _, (row_closed n).2, (row_closed n).1.isOpen_compl, mem_range_self a, h, disjoint_compl_right⟩
  · by_cases h : n = m
    · subst m
      obtain ⟨U,V,hU,hV,ha,hb,hd⟩ := t2_separation (show a ≠ b from fun h => hxy (by rw [h]))
      exact ⟨_, _, (pt_open n).isOpenMap U hU, (pt_open n).isOpenMap V hV,
        mem_image_of_mem _ ha, mem_image_of_mem _ hb, hd.image ((pt_open n).injective.injOn (s := univ)) (subset_univ _) (subset_univ _)⟩
    · have h' : pt m b ∈ (range (pt n : Row.{u} → X.{u}))ᶜ := by simp [h]
      exact ⟨_, _, (row_closed n).2, (row_closed n).1.isOpen_compl, mem_range_self a, h', disjoint_compl_right⟩

lemma not_para : ¬ ParacompactSpace X.{u} := by
  intro hp
  let := hp
  obtain ⟨s,hs,hc,hsub⟩ := exists_mem_nhds_isClosed_subset ((tail_open 0).mem_nhds (show none ∈ tail 0 from Or.inl rfl))
  obtain ⟨N,hN⟩ := tail_nhds hs
  have ht : (⊤ : Row.{u}) ∈ pt N ⁻¹' s := by
    by_contra hn
    have h := (hc.preimage (pt_open N).continuous).isOpen_compl.mem_nhds (show (⊤ : Row.{u}) ∈ (pt N ⁻¹' s)ᶜ from hn)
    obtain ⟨a,ha,has⟩ := nhds_top_basis.mem_iff.mp h
    obtain ⟨b,hab,hb⟩ := row_more ha
    exact has hab (hN (pt_mem_tail.mpr ⟨le_rfl,hb⟩))
  exact (lt_irrefl (⊤ : Row.{u})) (pt_mem_tail.mp (hsub ht)).2

lemma eventual_const {M : Type*} [MetricSpace M] (f : Ordinal.{u} → M) {a : Ordinal.{u}} (ha : a < w)
    (hf : ContinuousOn f (Ioo a w)) : ∃ b, a < b ∧ b < w ∧ ∀ c ∈ Ioo b w, f c = f b := by
  classical
  have small (ε : ℝ) (he : 0 < ε) : ∃ b ∈ Ioo a w, ∀ c ∈ Ioo b w, ∀ d ∈ Ioo b w, dist (f c) (f d) < ε := by
    by_contra! h
    choose l hl r hr hd using h
    let step : Ioo a w → Ioo a w := fun b =>
      ⟨max (l b b.property) (r b b.property), b.property.1.trans ((hl b b.property).1.trans_le (le_max_left _ _)),
        max_lt (hl b b.property).2 (hr b b.property).2⟩
    have hstart := (Cardinal.isSuccLimit_omega (1 : Ordinal.{u})).succ_lt ha
    let q : ℕ → Ioo a w := fun n => step^[n] ⟨Order.succ a, Order.lt_succ_of_not_isMax (not_isMax _), hstart⟩
    have hq n : q (n+1) = step (q n) := Function.iterate_succ_apply' _ _ _
    let L : ℕ → Ordinal.{u} := fun n => l (q n) (q n).property
    let R : ℕ → Ordinal.{u} := fun n => r (q n) (q n).property
    have hL n : (q n).val < L n ∧ L n ≤ (q (n+1)).val := ⟨(hl _ _).1, by rw [hq]; exact le_max_left _ _⟩
    have hR n : (q n).val < R n ∧ R n ≤ (q (n+1)).val := ⟨(hr _ _).1, by rw [hq]; exact le_max_right _ _⟩
    let s : Ordinal.{u} := ⨆ n, (q n).val
    have hsw : s < w := Ordinal.iSup_lt_omega_one fun n => (q n).property.2
    have hb : BddAbove (range fun n => (q n).val) := ⟨w, by rintro _ ⟨n,rfl⟩; exact (q n).property.2.le⟩
    have hqs n : (q n).val ≤ s := le_ciSup hb n
    have hs : s ∈ Ioo a w := ⟨(q 0).property.1.trans_le (hqs 0), hsw⟩
    have hqT : Tendsto (fun n => (q n).val) atTop (𝓝 s) :=
      tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => (hL n).1.le.trans (hL n).2) hb
    have hLT : Tendsto L atTop (𝓝 s) := tendsto_of_tendsto_of_tendsto_of_le_of_le hqT tendsto_const_nhds
      (fun n => (hL n).1.le) (fun n => (hL n).2.trans (hqs _))
    have hRT : Tendsto R atTop (𝓝 s) := tendsto_of_tendsto_of_tendsto_of_le_of_le hqT tendsto_const_nhds
      (fun n => (hR n).1.le) (fun n => (hR n).2.trans (hqs _))
    have hg := (hf s hs).continuousAt (isOpen_Ioo.mem_nhds hs)
    have hh := ((hg.tendsto.comp hLT).dist (hg.tendsto.comp hRT)).eventually (gt_mem_nhds (show dist (f s) (f s) < ε by simpa))
    obtain ⟨n, hn⟩ := hh.exists
    exact (not_lt_of_ge (hd (q n) (q n).property)) hn
  choose k hk hp using fun n : ℕ => small (1 / (n+1 : ℝ)) (by positivity)
  let t : Ordinal.{u} := ⨆ n, k n
  have ht : t < w := Ordinal.iSup_lt_omega_one fun n => (hk n).2
  have hkt n : k n ≤ t := le_ciSup ⟨w, by rintro _ ⟨m,rfl⟩; exact (hk m).2.le⟩ n
  let b := Order.succ t
  have htb : t < b := Order.lt_succ_of_not_isMax (not_isMax _)
  have hbw : b < w := (Cardinal.isSuccLimit_omega 1).succ_lt ht
  refine ⟨b, (hk 0).1.trans ((hkt 0).trans_lt htb), hbw, fun c hc => ?_⟩
  apply dist_eq_zero.mp
  by_contra hne
  have hd : 0 < dist (f c) (f b) := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
  exact (not_lt_of_ge hn.le) (hp n c ⟨((hkt n).trans_lt htb).trans hc.1, hc.2⟩ b
    ⟨(hkt n).trans_lt htb, hbw⟩)

lemma stabilize {M : Type*} [MetricSpace M] {S : Set X.{u}} (hS : IsOpen S) (j : ℕ)
    {x : S} (hx : x.val = pt j ⊤) {V : Set S} (hV : IsOpen V) (hxV : x ∈ V) (f : S → M)
    (hf : ContinuousOn f (V \ {x})) :
    ∃ y ∈ V \ {x}, ∀ᶠ z in 𝓝 x, z = x ∨ (z ∈ V \ {x} ∧ f z = f y) := by
  classical
  let W := Subtype.val '' V
  have hW : IsOpen W := hS.isOpenEmbedding_subtypeVal.isOpenMap _ hV
  have hxW : pt j ⊤ ∈ W := hx ▸ mem_image_of_mem Subtype.val hxV
  obtain ⟨a,ha,haW⟩ := nhds_top_basis.mem_iff.mp (((pt_open j).continuous.isOpen_preimage _ hW).mem_nhds hxW)
  have row_mem (c : Row.{u}) (hc : a < c) : pt j c ∈ W := haW hc
  let g (c : Ordinal.{u}) : M := if hc : c ≤ w then
    if hs : pt j ⟨c,hc⟩ ∈ S then f ⟨_,hs⟩ else f x else f x
  let e (c : Ioo a.val w) : S :=
    ⟨pt j ⟨c.val,c.property.2.le⟩, by
      obtain ⟨z,_,hz⟩ := row_mem ⟨c.val,c.property.2.le⟩ (show a.val < c.val from c.property.1)
      rw [← hz]; exact z.property⟩
  have he : Continuous e := by
    apply Continuous.subtype_mk
    exact (pt_open j).continuous.comp (continuous_subtype_val.subtype_mk _)
  have heV (c : Ioo a.val w) : e c ∈ V \ {x} := by
    obtain ⟨z,hz,heq⟩ := row_mem ⟨c.val,c.property.2.le⟩ (show a.val < c.val from c.property.1)
    have hez : e c = z := Subtype.ext heq.symm
    refine ⟨hez ▸ hz, ?_⟩
    intro h
    have hh : e c = x := h
    have hn := (pt_open j).injective ((congrArg Subtype.val hh).trans hx)
    exact (ne_of_lt c.property.2) (congrArg Subtype.val hn)
  have hge (c : Ioo a.val w) : g c = f (e c) := by
    have H : pt j ⟨c.val,c.property.2.le⟩ ∈ S := (e c).property
    simp only [g, dif_pos c.property.2.le, dif_pos H]
    rfl
  have hg : ContinuousOn g (Ioo a.val w) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hf.comp_continuous he heV).congr fun c => (hge c).symm
  obtain ⟨b,hab,hbw,hb⟩ := eventual_const g ha hg
  let y := e ⟨b,hab,hbw⟩
  refine ⟨y, heV _, ?_⟩
  have hO := (pt_open j).isOpenMap _ (isOpen_Ioi (a := (⟨b,hbw.le⟩ : Row.{u})))
  have hxO : x.val ∈ pt j '' Ioi (⟨b,hbw.le⟩ : Row.{u}) := by
    rw [hx]; exact mem_image_of_mem _ (show (⟨b,hbw.le⟩ : Row.{u}) < ⊤ from hbw)
  filter_upwards [(hO.preimage continuous_subtype_val).mem_nhds hxO] with z hz
  obtain ⟨c,hc,hcz⟩ := hz
  by_cases ht : c = ⊤
  · exact Or.inl (Subtype.ext (hcz.symm.trans (ht ▸ hx.symm)))
  · have hc' : c.val ∈ Ioo b w := ⟨hc, lt_of_le_of_ne c.property (fun h => ht (Subtype.ext h))⟩
    let c' : Ioo a.val w := ⟨c.val,hab.trans hc'.1,hc'.2⟩
    have hz' : e c' = z := Subtype.ext hcz
    refine Or.inr ⟨hz' ▸ heV c', ?_⟩
    rw [← hz', ← hge c', show f y = g b from (hge ⟨b,hab,hbw⟩).symm]
    exact hb _ hc'

lemma row_compact : IsCompact (Set.Iic (w : Ordinal.{u})) := by
  rw [← Icc_bot]
  exact isCompact_Icc

instance : CompactSpace Row.{u} := isCompact_iff_compactSpace.mp row_compact

lemma row_clopen {a : Row.{u}} {s : Set Row.{u}} (h : s ∈ 𝓝 a) :
    ∃ v : Set Row.{u}, IsClopen v ∧ a ∈ v ∧ v ⊆ s := by
  have hc (b : Row.{u}) : IsClopen (Iic b) :=
    ⟨isClosed_Iic, by
      have eq : (Iic b : Set Row.{u}) = Subtype.val ⁻¹' Iio (Order.succ b.val) := by
        ext c
        exact (Order.lt_succ_iff_of_not_isMax (not_isMax b.val)).symm
      rw [eq]
      exact isOpen_Iio.preimage continuous_subtype_val⟩
  by_cases ha : ∃ l, l < a
  · obtain ⟨l,hl,hs⟩ := exists_Ioc_subset_of_mem_nhds h ha
    have eq : Ioc l a = Iic a ∩ (Iic l)ᶜ := by ext z; simp [and_comm]
    refine ⟨Ioc l a, ?_, ⟨hl,le_rfl⟩, hs⟩
    rw [eq]
    exact ⟨(hc a).1.inter (hc l).2.isClosed_compl, (hc a).2.inter (hc l).1.isOpen_compl⟩
  · exact ⟨Iic a, hc a, (show a ≤ a from le_rfl), fun y hy => by
      have hy' : y = a := le_antisymm hy (le_of_not_gt (fun h => ha ⟨y,h⟩))
      rw [hy']; exact mem_of_mem_nhds h⟩

lemma finite_select {B : Type*} [TopologicalSpace B] (K : Set B) (hK : IsCompact K) (U : B → Set B)
    (h : ∀ x ∈ K, ∃ v : Set B, IsClopen v ∧ x ∈ v ∧ v ⊆ U x) :
    ∃ f : B → B, (∀ x ∈ K, x ∈ U (f x)) ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = f x := by
  classical
  by_cases hB : Nonempty B
  · obtain ⟨b₀⟩ := hB
    choose v hv hm hsub using fun x : K => h x x.property
    obtain ⟨I,hI⟩ := hK.elim_finite_subcover v (fun x => (hv x).2)
      (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hm ⟨x,hx⟩⟩)
    have go (J : Finset K) : ∃ f : B → B, (∀ x ∈ ⋃ i ∈ J, v i, x ∈ U (f x)) ∧
        ∀ x : B, ∀ᶠ y in 𝓝 x, f y = f x := by
      induction J using Finset.induction_on with
      | empty => exact ⟨fun _ => b₀, by simp, fun _ => Eventually.of_forall fun _ => rfl⟩
      | insert i J hi ih =>
        obtain ⟨f,hf,hl⟩ := ih
        refine ⟨(v i).piecewise (fun _ => i.val) f, ?_, ?_⟩
        · intro x hx
          by_cases hxi : x ∈ v i
          · simpa [Set.piecewise, hxi] using hsub i hxi
          · obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx
            have hjJ := (Finset.mem_insert.mp hj).resolve_left (fun he => hxi (he ▸ hxj))
            simpa [Set.piecewise, hxi] using hf x (mem_iUnion₂.mpr ⟨j,hjJ,hxj⟩)
        · intro x
          by_cases hx : x ∈ v i
          · filter_upwards [(hv i).2.mem_nhds hx] with y hy
            simp [Set.piecewise, hx, hy]
          · filter_upwards [(hv i).1.isOpen_compl.mem_nhds (show x ∈ (v i)ᶜ from hx), hl x] with y hy hxy
            simpa [Set.piecewise, hx, (show y ∉ v i from hy)] using hxy
    obtain ⟨f,hf,hl⟩ := go I
    exact ⟨f, fun x hx => hf x (hI hx), fun x _ => hl x⟩
  · exact ⟨id, fun x _ => (hB ⟨x⟩).elim, fun x _ => (hB ⟨x⟩).elim⟩

lemma row_select {S : Set X.{u}} (hS : IsClopen S) (j : ℕ) (U : S → Set S)
    (hU : ∀ x, IsOpen (U x) ∧ x ∈ U x) :
    ∃ f : S → S, (∀ x : S, x.val ∈ range (pt j) → x ∈ U (f x)) ∧
      ∀ x : S, x.val ∈ range (pt j) → ∀ᶠ y in 𝓝 x, f y = f x := by
  let K : Set S := Subtype.val ⁻¹' range (pt j)
  have hEmb : IsClosedEmbedding (Subtype.val : S → X.{u}) := hS.1.isClosedEmbedding_subtypeVal
  have hK : IsCompact K := hEmb.isCompact_preimage (isCompact_range (pt_open j).continuous)
  refine finite_select K hK U fun x hx => ?_
  obtain ⟨a,ha⟩ := hx
  have hO := hS.2.isOpenEmbedding_subtypeVal.isOpenMap (U x) (hU x).1
  have hax : pt j a ∈ Subtype.val '' U x := ha ▸ mem_image_of_mem Subtype.val (hU x).2
  obtain ⟨v,hv,hm,hsub⟩ := row_clopen (((pt_open j).continuous.isOpen_preimage _ hO).mem_nhds hax)
  refine ⟨Subtype.val ⁻¹' (pt j '' v), ⟨?_, ((pt_open j).isOpenMap _ hv.2).preimage continuous_subtype_val⟩, ?_, ?_⟩
  · exact ((hv.1.isCompact.image (pt_open j).continuous).isClosed).preimage continuous_subtype_val
  · exact ⟨a,hm,ha⟩
  · rintro y ⟨b,hb,hy⟩
    obtain ⟨z,hz,hzy⟩ := hsub hb
    exact Subtype.ext (hzy.trans hy) ▸ hz

section
variable {B : Type*} [TopologicalSpace B] (n : ℕ) (E : B → Type*)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (Fin n → ℝ) E)] [FiberBundle (Fin n → ℝ) E]
  [VectorBundle ℝ (Fin n → ℝ) E]

noncomputable def form {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : V ≃L[ℝ] (Fin n → ℝ)) : V →L[ℝ] V →L[ℝ] ℝ :=
  let d := (q.trans (EuclideanSpace.equiv (Fin n) ℝ).symm : V →L[ℝ] EuclideanSpace ℝ (Fin n))
  ((ContinuousLinearMap.compL ℝ V (EuclideanSpace ℝ (Fin n)) ℝ).flip d).comp ((innerSL ℝ).comp d)

lemma form_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : V ≃L[ℝ] (Fin n → ℝ)) (v z : V) :
    form n q v z = inner ℝ (q.trans (EuclideanSpace.equiv (Fin n) ℝ).symm v)
      (q.trans (EuclideanSpace.equiv (Fin n) ℝ).symm z) := by simp [form]

lemma form_bdd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : V ≃L[ℝ] (Fin n → ℝ)) : Bornology.IsVonNBounded ℝ {v : V | form n q v v < 1} := by
  let d := q.trans (EuclideanSpace.equiv (Fin n) ℝ).symm
  refine ((NormedSpace.isVonNBounded_closedBall ℝ (EuclideanSpace ℝ (Fin n)) 1).image d.symm.toContinuousLinearMap).subset ?_
  intro v hv
  refine ⟨d v, ?_, d.symm_apply_apply v⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have H : ‖d v‖ ^ 2 < 1 := by simpa [form_apply, d, real_inner_self_eq_norm_sq] using hv
  nlinarith [norm_nonneg (d v)]

lemma metric_of_frames (q : ∀ x, E x ≃L[ℝ] (Fin n → ℝ))
    (hq : ∀ x : B, ∃ (z : B) (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)),
      ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ (trivializationAt (Fin n → ℝ) E z).baseSet,
        q y = ((trivializationAt (Fin n → ℝ) E z).continuousLinearEquivAt ℝ y hy).trans L) :
    Nonempty (ContinuousRiemannianMetric (Fin n → ℝ) E) := by
  let F := Fin n → ℝ
  refine ⟨⟨fun x => form n (q x), fun x v z => ?_, fun x v hv => ?_, fun x => form_bdd n (q x), ?_⟩⟩
  · simp only [form_apply]; exact real_inner_comm _ _
  · rw [form_apply, real_inner_self_eq_norm_sq]
    let d := (q x).trans (EuclideanSpace.equiv (Fin n) ℝ).symm
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.2 (fun h => hv (d.injective (h.trans (map_zero d).symm))))
  · refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨z,L,h⟩ := hq x
    let e := trivializationAt F E z
    let er := trivializationAt ℝ (Bundle.Trivial B ℝ) z
    let e1 := e.continuousLinearMap (RingHom.id ℝ) er
    let eh := e.continuousLinearMap (RingHom.id ℝ) e1
    obtain ⟨hx,_⟩ := mem_of_mem_nhds h
    have hx' : x ∈ eh.baseSet := by simpa [eh, e1, er, e, hom_trivializationAt_baseSet] using hx
    refine eh.continuousAt_of_comp_left continuousAt_id hx' ?_
    have hEq : (eh ∘ fun y => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) y (form n (q y))) =ᶠ[𝓝 x]
        (fun y => (y, form n L)) := by
      filter_upwards [h] with y hy
      obtain ⟨hy, hq⟩ := hy
      have he1 : y ∈ e1.baseSet := by simpa [e1, er, e, hom_trivializationAt_baseSet] using hy
      have her : y ∈ er.baseSet := by simp [er]
      dsimp only [Function.comp_apply]
      rw [hq]
      refine Prod.ext rfl ?_
      ext v w
      simp only [eh, Trivialization.continuousLinearMap_apply, ContinuousLinearMap.comp_apply]
      rw [Trivialization.continuousLinearMapAt_apply_of_mem _ _ he1]
      simp only [e1, Trivialization.continuousLinearMap_apply, ContinuousLinearMap.comp_apply]
      rw [Trivialization.continuousLinearMapAt_apply_of_mem _ _ her]
      have hs (a : F) : ((trivializationAt (Fin n → ℝ) E z)
          ⟨y, (trivializationAt (Fin n → ℝ) E z).symm y a⟩).2 = a :=
        (e.continuousLinearEquivAt ℝ y hy).apply_symm_apply a
      simp [er, form_apply, ← Trivialization.symm_continuousLinearEquivAt_eq' _ hy, e, hs]
    exact (continuousAt_id.prodMk continuousAt_const).congr_of_eventuallyEq hEq

end

section
variable {S : Set X.{u}} (n : ℕ) (E : S → Type*)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (Fin n → ℝ) E)] [FiberBundle (Fin n → ℝ) E]
  [VectorBundle ℝ (Fin n → ℝ) E]

set_option maxHeartbeats 1000000 in
lemma exist_frames (hS : IsClopen S) : ∃ q : ∀ x, E x ≃L[ℝ] (Fin n → ℝ),
    ∀ x : S, ∃ (z : S) (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)),
      ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ (trivializationAt (Fin n → ℝ) E z).baseSet,
        q y = ((trivializationAt (Fin n → ℝ) E z).continuousLinearEquivAt ℝ y hy).trans L := by
  classical
  let F := Fin n → ℝ
  let e := trivializationAt F E
  let U (x : S) := (e x).baseSet
  have hU (x : S) : IsOpen (U x) ∧ x ∈ U x := ⟨(e x).open_baseSet, FiberBundle.mem_baseSet_trivializationAt' x⟩
  by_cases hne : Nonempty S
  swap
  · exact ⟨fun x => (hne ⟨x⟩).elim, fun x => (hne ⟨x⟩).elim⟩
  obtain ⟨x₀⟩ := hne
  obtain ⟨N,p,hp⟩ : ∃ (N : ℕ) (p : S), ∀ x : S, x.val ∈ tail N → x ∈ U p := by
    by_cases hs : (none : X.{u}) ∈ S
    · let p : S := ⟨none,hs⟩
      have h := hS.2.isOpenEmbedding_subtypeVal.isOpenMap (U p) (hU p).1
      obtain ⟨N,hN⟩ := tail_nhds (h.mem_nhds (mem_image_of_mem Subtype.val (hU p).2))
      refine ⟨N,p,fun x hx => ?_⟩
      obtain ⟨y,hy,he⟩ := hN hx
      exact Subtype.ext he ▸ hy
    · obtain ⟨N,hN⟩ := tail_nhds (hS.1.isOpen_compl.mem_nhds (show none ∈ Sᶜ from hs))
      exact ⟨N,x₀,fun x hx => (hN hx x.property).elim⟩
  let A : Set S := Subtype.val ⁻¹' tail N
  let D : Set S := {x | ∃ j : ℕ, N ≤ j ∧ x.val = pt j ⊤}
  have hAD {x : S} (hx : x ∈ D) : x ∉ A := by
    obtain ⟨j,_,hj⟩ := hx
    intro hx
    have hh : x.val ∈ tail N := hx
    rw [hj] at hh
    exact (lt_irrefl _) (pt_mem_tail.mp hh).2
  have early (j : ℕ) (hj : j < N) {x : S} (hx : x.val ∈ range (pt j)) :
      x ∉ A ∧ x ∉ D ∧ idx x.val = j := by
    obtain ⟨a,ha⟩ := hx
    refine ⟨?_, ?_, by rw [← ha]; rfl⟩
    · intro h
      have hh : x.val ∈ tail N := h
      rw [← ha] at hh
      exact (not_le_of_gt hj) (pt_mem_tail.mp hh).1
    · rintro ⟨k,hk,hx⟩
      rw [← ha] at hx
      obtain ⟨rfl,_⟩ := pt_eq_pt.mp hx
      exact (not_le_of_gt hj) hk
  have early_ex {x : S} (hA : x ∉ A) (hD : x ∉ D) : ∃ j < N, x.val ∈ range (pt j) := by
    rcases cases_pt x.val with h | ⟨j,a,h⟩
    · exact (hA (show x.val ∈ tail N from Or.inl h)).elim
    · refine ⟨j, lt_of_not_ge (fun hn => ?_), ⟨a,h.symm⟩⟩
      by_cases ha : a = ⊤
      · exact hD ⟨j,hn,ha ▸ h⟩
      · exact hA (show x.val ∈ tail N from Or.inr ⟨j,a,hn,lt_top_iff_ne_top.mpr ha,h⟩)
  choose k hk hkl using fun j => row_select hS j U hU
  let changeE (x y : S) := (e x).coordChangeL ℝ (e p) y
  have link (x : S) (hx : x ∈ D) : ∃ L : F ≃L[ℝ] F, ∀ᶠ y in 𝓝 x,
      y = x ∨ (y ∈ A ∧ y ∈ U x ∧ changeE x y = L) := by
    obtain ⟨j,hj,hxj⟩ := hx
    let V : Set S := (Subtype.val ⁻¹' range (pt j)) ∩ U x
    have hV : IsOpen V := ((row_closed j).2.preimage continuous_subtype_val).inter (hU x).1
    have hxV : x ∈ V := ⟨⟨⊤,hxj.symm⟩,(hU x).2⟩
    have inc {y : S} (hy : y ∈ V \ {x}) : y ∈ A ∧ y ∈ U x := by
      obtain ⟨a,ha⟩ := hy.1.1
      have hne : a ≠ ⊤ := by
        intro eq
        apply hy.2
        exact Subtype.ext (ha.symm.trans (eq ▸ hxj.symm))
      exact ⟨show y.val ∈ tail N from Or.inr ⟨j,a,hj,lt_top_iff_ne_top.mpr hne,ha.symm⟩, hy.1.2⟩
    let f (y : S) : F →L[ℝ] F := changeE x y
    have hf : ContinuousOn f (V \ {x}) :=
      (continuousOn_coordChange ℝ (e x) (e p)).mono (fun y hy => ⟨(inc hy).2, hp y (inc hy).1⟩)
    obtain ⟨y,_,hy⟩ := stabilize hS.2 j hxj hV hxV f hf
    refine ⟨changeE x y, ?_⟩
    filter_upwards [hy] with z hz
    rcases hz with h | ⟨h,hf⟩
    · exact Or.inl h
    · exact Or.inr ⟨(inc h).1,(inc h).2, DFunLike.ext _ _ (fun v => DFunLike.congr_fun hf v)⟩
  choose L hL using link
  let C (x : S) := if x ∈ A then p else if x ∈ D then x else k (idx x.val) x
  let T (x : S) : F ≃L[ℝ] F := if hx : x ∈ D then L x hx else ContinuousLinearEquiv.refl ℝ F
  have hC (x : S) : x ∈ U (C x) := by
    by_cases hx : x ∈ A
    · simpa [C,hx] using hp x hx
    by_cases hd : x ∈ D
    · simpa [C,hx,hd] using (hU x).2
    obtain ⟨j,hj,hxj⟩ := early_ex hx hd
    simpa [C,hx,hd,(early j hj hxj).2.2] using hk j x hxj
  let q (x : S) := ((e (C x)).continuousLinearEquivAt ℝ x (hC x)).trans (T x)
  refine ⟨q, fun x => ?_⟩
  have spec (y z : S) (M : F ≃L[ℝ] F) (hz : C y = z) (hm : T y = M) :
      ∃ hy : y ∈ U z, q y = ((e z).continuousLinearEquivAt ℝ y hy).trans M := by
    subst z
    subst M
    exact ⟨hC y,rfl⟩
  by_cases hx : x ∈ A
  · refine ⟨p,ContinuousLinearEquiv.refl ℝ F,?_⟩
    filter_upwards [(tail_open N |>.preimage continuous_subtype_val).mem_nhds hx] with y hy
    have hy' : y ∈ A := hy
    have hd : y ∉ D := fun h => hAD h hy'
    exact spec _ _ _ (if_pos hy') (dif_neg hd)
  by_cases hd : x ∈ D
  · refine ⟨x,L x hd,?_⟩
    filter_upwards [hL x hd] with y hy
    rcases hy with rfl | ⟨hy,hyu,hyL⟩
    · exact spec _ _ _ (by simp [C,hx,hd]) (dif_pos hd)
    · have hn : y ∉ D := fun h => hAD h hy
      obtain ⟨hyp,hqy⟩ := spec y p (ContinuousLinearEquiv.refl ℝ F) (if_pos hy) (dif_neg hn)
      refine ⟨hyu,?_⟩
      rw [hqy, ← hyL]
      have hh := Trivialization.comp_continuousLinearEquivAt_eq_coord_change (R := ℝ) (e x) (e p) (b := y) ⟨hyu,hyp⟩
      change ((e p).continuousLinearEquivAt ℝ y hyp).trans (ContinuousLinearEquiv.refl ℝ F) =
        ((e x).continuousLinearEquivAt ℝ y hyu).trans ((e x).coordChangeL ℝ (e p) y)
      rw [← hh]
      apply DFunLike.ext
      intro v
      simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨j,hj,hxj⟩ := early_ex hx hd
  refine ⟨k j x,ContinuousLinearEquiv.refl ℝ F,?_⟩
  have hN : ∀ᶠ y : S in 𝓝 x, y.val ∈ range (pt j) :=
    ((row_closed j).2.preimage continuous_subtype_val).mem_nhds hxj
  filter_upwards [hN,hkl j x hxj] with y hy he
  obtain ⟨hyA,hyD,hi⟩ := early j hj hy
  exact spec _ _ _ (by simp [C,hyA,hyD,hi,he]) (dif_neg hyD)

end
end OMA.M149138

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149138.main) := by
  classical
  intro h
  apply OMA.M149138.not_para
  apply h OMA.M149138.X
  intro r E _ _ _ _ _
  have hM (n : ℕ) : Nonempty (ContinuousRiemannianMetric (Fin n → ℝ) (E n)) := by
    obtain ⟨q,hq⟩ := OMA.M149138.exist_frames n (E n) (r.isLocallyConstant.isClopen_fiber n)
    exact OMA.M149138.metric_of_frames n (E n) q hq
  exact ⟨fun n => Classical.choice (hM n)⟩
