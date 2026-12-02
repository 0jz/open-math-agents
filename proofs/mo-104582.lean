import OMAStatements.S_mo_104582

open Set Topology TopologicalSpace MeasureTheory OMA.S_mo_104582
open scoped unitInterval

namespace OMA.Epi

lemma sliceLSC {X : Type*} [TopologicalSpace X] {g : X × I → ENNReal}
    (hg : LowerSemicontinuous g) (a : X) : LowerSemicontinuous (fun x => g (a, x)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  exact (hg.isOpen_preimage y).preimage (continuous_const.prodMk continuous_id)

def slices {X : Type*} [TopologicalSpace X] {g : X × I → ENNReal}
    (hg : LowerSemicontinuous g) (a : X) : LSC := ⟨_, sliceLSC hg a⟩

lemma closedHit {X : Type*} [TopologicalSpace X] {g : X × I → ENNReal}
    (hg : LowerSemicontinuous g) {K : Set (I × NNReal)} (hK : IsCompact K) :
    IsClosed {a : X | (finiteEpigraph (slices hg a) ∩ K).Nonempty} := by
  let S : Set (X × K) := {q | g (q.1, q.2.val.1) ≤ (q.2.val.2 : ENNReal)}
  have hc : IsClosed S := hg.isClosed_epigraph.preimage
    ((continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
      (ENNReal.continuous_coe.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  convert isClosedMap_fst_of_compactSpace S hc using 1
  ext a
  constructor
  · rintro ⟨p, hp, hk⟩
    exact ⟨(a, ⟨p, hk⟩), hp, rfl⟩
  · rintro ⟨⟨b, p⟩, hp, rfl⟩
    exact ⟨p.val, hp, p.property⟩

lemma measurableHit {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {g : X × I → ENNReal}
    (hg : LowerSemicontinuous g) {U : Set (I × NNReal)} (hU : IsOpen U) :
    MeasurableSet {a : X | (finiteEpigraph (slices hg a) ∩ U).Nonempty} := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have hs : IsSigmaCompact U := by
    rw [isSigmaCompact_iff_sigmaCompactSpace]
    infer_instance
  rcases hs with ⟨K, hK, rfl⟩
  rw [show {a : X | (finiteEpigraph (slices hg a) ∩ ⋃ n, K n).Nonempty} =
      ⋃ n, {a : X | (finiteEpigraph (slices hg a) ∩ K n).Nonempty} by
    ext a
    simp only [Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, Set.mem_iUnion]
    tauto]
  exact MeasurableSet.iUnion (fun n => (closedHit hg (hK n)).measurableSet)

lemma measurableSlices {X : Type*} [tX : TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {g : X × I → ENNReal}
    (hg : LowerSemicontinuous g) :
    @Measurable X LSC _ (@borel LSC epigraphTopology) (slices hg) := by
  let F := slices hg
  obtain ⟨U, hU⟩ := exists_seq_basis (I × NNReal)
  obtain ⟨B, hBc, _, hB⟩ := exists_countable_basis X
  let H : ℕ → Set X := fun n => {a | (finiteEpigraph (F a) ∩ U n).Nonempty}
  have hm : ∀ A ∈ B ∪ range H, MeasurableSet A := by
    rintro A (hA | ⟨n, rfl⟩)
    · exact (hB.isOpen hA).measurableSet
    · exact measurableHit hg (hU.isOpen (mem_range_self n))
  have heB : tX = generateFrom B := hB.eq_generateFrom
  have ho (K : Set (I × NNReal)) (hK : IsCompact K) :
      IsOpen {a | (finiteEpigraph (F a) ∩ K).Nonempty}ᶜ := (closedHit hg hK).isOpen_compl
  let t : TopologicalSpace X := generateFrom (B ∪ range H)
  have hcnt : @SecondCountableTopology X t := ⟨⟨_, hBc.union (countable_range H), rfl⟩⟩
  have ht : t ≤ tX := heB ▸ generateFrom_anti (subset_union_left : B ⊆ B ∪ range H)
  have hb : @borel X t ≤ ‹MeasurableSpace X› := by
    rw [@borel_eq_generateFrom_of_subbasis X (B ∪ range H) t hcnt rfl]
    exact MeasurableSpace.generateFrom_le hm
  have hc : @Continuous X LSC t epigraphTopology F := by
    unfold epigraphTopology
    apply continuous_generateFrom_iff.mpr
    rintro _ (⟨W, hW, rfl⟩ | ⟨K, hK, rfl⟩)
    · have he : F ⁻¹' {f | (finiteEpigraph f ∩ W).Nonempty} =
          ⋃ (n : ℕ) (_ : U n ⊆ W), H n := by
        ext a
        simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, H]
        constructor
        · rintro ⟨p, hp, hw⟩
          obtain ⟨_, ⟨n, rfl⟩, hn, hsub⟩ := hU.exists_subset_of_mem_open hw hW
          exact ⟨n, hsub, p, hp, hn⟩
        · rintro ⟨n, hn, p, hp, hpn⟩
          exact ⟨p, hp, hn hpn⟩
      rw [he]
      exact @isOpen_iUnion X _ t _ (fun n => @isOpen_iUnion X _ t _ (fun _ =>
        isOpen_generateFrom_of_mem (Or.inr (mem_range_self n))))
    · have he : F ⁻¹' {f | Disjoint (finiteEpigraph f) K} =
          {a | (finiteEpigraph (F a) ∩ K).Nonempty}ᶜ := by
        ext a
        simp [Set.disjoint_left, Set.Nonempty]
      rw [he]
      exact ht _ (ho K hK)
  exact fun V hV => hb _ (@Continuous.borel_measurable X LSC t epigraphTopology F hc V hV)

lemma lscGdelta {Y : Type*} [TopologicalSpace Y] {G : Set Y} (hG : IsGδ G) :
    ∃ g : Y → ENNReal, LowerSemicontinuous g ∧ ∀ p, g p = ⊤ ↔ p ∈ G := by
  classical
  obtain ⟨U, hU, rfl⟩ := hG.eq_iInter_nat
  let V : ℕ → Set Y := fun n => ⋂ k : Fin (n+1), U k.val
  have hv (n : ℕ) : IsOpen (V n) := isOpen_iInter_of_finite fun k => hU k.val
  let g : Y → ENNReal := fun p => ⨆ n : ℕ, (V n).indicator (fun _ => (n : ENNReal)) p
  refine ⟨g, lowerSemicontinuous_iSup (fun n => (hv n).lowerSemicontinuous_indicator bot_le), ?_⟩
  intro p
  by_cases hp : p ∈ ⋂ n, U n
  · simp only [hp, iff_true]
    have hm (n : ℕ) : p ∈ V n := mem_iInter.mpr fun k => mem_iInter.mp hp k.val
    simp only [g, indicator_of_mem (hm _)]
    exact ENNReal.iSup_natCast
  · simp only [hp, iff_false]
    obtain ⟨k, hk⟩ : ∃ k, p ∉ U k := by simpa only [mem_iInter, not_forall] using hp
    have hb : g p ≤ (k : ENNReal) := by
      apply iSup_le
      intro n
      by_cases hn : k ≤ n
      · have hnot : p ∉ V n := fun h => hk (mem_iInter.mp h ⟨k, by omega⟩)
        rw [indicator_of_notMem hnot]
        exact bot_le
      · by_cases h : p ∈ V n
        · rw [indicator_of_mem h]
          exact_mod_cast (show n ≤ k by omega)
        · rw [indicator_of_notMem h]
          exact bot_le
    exact ne_of_lt (hb.trans_lt (ENNReal.natCast_lt_top k))

lemma projectionMeasurable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (h : @MeasurableSet LSC (@borel LSC epigraphTopology) {f : LSC | ∀ x : I, f.val x ≠ ⊤})
    {G : Set (X × I)} (hG : IsGδ G) :
    MeasurableSet {a : X | ∃ x : I, (a, x) ∈ G} := by
  obtain ⟨g, hg, he⟩ := lscGdelta hG
  convert ((measurableSlices hg) h).compl using 1
  ext a
  change (∃ x : I, (a,x) ∈ G) ↔ ¬ ∀ x : I, g (a,x) ≠ ⊤
  simp only [not_forall, not_not, he]

abbrev Baire := ℕ → ℕ

lemma baireInInterval : ∃ e : Baire → I, IsEmbedding e ∧ IsGδ (range e) := by
  let row : ENat → ℕ → Bool := fun n k => decide (n = ↑k)
  have hr : Continuous row := by
    apply continuous_pi
    intro k
    apply continuous_def.mpr
    intro s hs
    have h1 : IsOpen ({(k : ENat)} : Set ENat) := ENat.isOpen_singleton (ENat.natCast_ne_top k)
    have h2 : IsOpen ({(k : ENat)} : Set ENat)ᶜ := isClosed_singleton.isOpen_compl
    have eq : (fun n : ENat => row n k) ⁻¹' s =
        (⋃ (_ : true ∈ s), ({(k : ENat)} : Set ENat)) ∪
        (⋃ (_ : false ∈ s), ({(k : ENat)} : Set ENat)ᶜ) := by
      ext n
      by_cases hn : n = (k : ENat) <;> simp [row, hn]
    rw [eq]
    exact (isOpen_iUnion fun _ => h1).union (isOpen_iUnion fun _ => h2)
  have hri : Function.Injective row := by
    intro x y he
    by_contra hn
    by_cases hx : x = ⊤
    · have hy : y ≠ ⊤ := fun h => hn (hx.trans h.symm)
      lift y to ℕ using hy
      have hm := congrFun he y
      simp [row, hx] at hm
    · lift x to ℕ using hx
      have hm := congrFun he x
      simp [row, Ne.symm hn] at hm
  have : CompactSpace ENat := inferInstance
  have hre : IsEmbedding row := (IsClosedEmbedding.of_continuous_injective_isClosedMap hr hri
    (fun _ hc => (hc.isCompact.image hr).isClosed)).isEmbedding
  have hb : IsEmbedding (Pi.map (fun _ : ℕ => row)) := IsEmbedding.piMap (fun _ => hre)
  let h := cantorSpaceHomeomorphNatToCantorSpace.symm.trans cantorSetHomeomorphNatToBool.symm
  let sub : cantorSet → I := fun x => ⟨x.val, cantorSet_subset_unitInterval x.property⟩
  have hs : IsEmbedding sub := IsEmbedding.of_comp
    (continuous_subtype_val.subtype_mk _) continuous_subtype_val IsEmbedding.subtypeVal
  let F : (ℕ → ENat) → I := sub ∘ h ∘ Pi.map (fun _ : ℕ => row)
  have hF : IsEmbedding F := hs.comp (h.isEmbedding.comp hb)
  let N : Baire → (ℕ → ENat) := Pi.map (fun _ => (Nat.cast : ℕ → ENat))
  have hN : IsEmbedding N := IsEmbedding.piMap (fun _ => ENat.isEmbedding_natCast)
  have hR : IsGδ (range N) := by
    rw [show range N = ⋂ i : ℕ, (fun p : ℕ → ENat => p i) ⁻¹' Iio ⊤ by
      rw [show range N = univ.pi (fun _ : ℕ => range (Nat.cast : ℕ → ENat)) by
        ext p
        simp only [mem_range, funext_iff, mem_pi, mem_univ, true_implies]
        exact ⟨fun ⟨q, hq⟩ i => ⟨q i, hq i⟩, fun h => ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩⟩]
      ext p
      simp [ENat.range_natCast]]
    exact IsGδ.iInter_of_isOpen (fun i => isOpen_Iio.preimage (continuous_apply i))
  refine ⟨F ∘ N, hF.comp hN, ?_⟩
  have hFr : IsClosed (range F) := (isCompact_range hF.continuous).isClosed
  obtain ⟨U, hu, he⟩ := hR.eq_iInter_nat
  choose W hWo hW using fun n => hF.isInducing.isOpen_iff.mp (hu n)
  rw [show range (F ∘ N) = (⋂ n, W n) ∩ range F by
    rw [range_comp, he, ← image_preimage_eq_inter_range]
    congr 1
    simp only [preimage_iInter, hW]]
  exact (IsGδ.iInter_of_isOpen hWo).inter hFr.isGδ

lemma liftClosedProjection {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    {C : Set (X × Baire)} (hC : IsClosed C) :
    ∃ G : Set (X × I), IsGδ G ∧
      ∀ a, (∃ x : I, (a,x) ∈ G) ↔ (∃ x : Baire, (a,x) ∈ C) := by
  obtain ⟨e, he, hR⟩ := baireInInterval
  let F : X × Baire → X × I := Prod.map id e
  have hF : IsEmbedding F := IsEmbedding.id.prodMap he
  obtain ⟨D, hD, hde⟩ := hF.isInducing.image_eq_isClosed_inter_range hC
  refine ⟨F '' C, ?_, ?_⟩
  · rw [hde, show range F = Prod.snd ⁻¹' range e by
      ext ⟨a,x⟩
      constructor
      · rintro ⟨⟨b,y⟩, hy⟩
        exact ⟨y, congrArg Prod.snd hy⟩
      · rintro ⟨y, hy⟩
        exact ⟨(a,y), congrArg (fun z => (a,z)) hy⟩]
    exact hD.isGδ.inter (hR.preimage continuous_snd)
  · intro a
    constructor
    · rintro ⟨x, ⟨⟨b,y⟩, hy, hEq⟩⟩
      have hba : b = a := congrArg Prod.fst hEq
      exact ⟨y, hba ▸ hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨e y, (a,y), hy, rfl⟩

lemma universalClosed : ∃ C : Set (Baire × (Baire × Baire)), IsClosed C ∧
    ∀ D : Set (Baire × Baire), IsClosed D → ∃ c : Baire, ∀ q, (c,q) ∈ C ↔ q ∈ D := by
  classical
  obtain ⟨U, hU⟩ := exists_seq_basis (Baire × Baire)
  let V (n : ℕ) : Set (Baire × (Baire × Baire)) := {c : Baire | c n = 1} ×ˢ U n
  have hv (n : ℕ) : IsOpen (V n) :=
    ((isOpen_discrete ({1} : Set ℕ)).preimage (continuous_apply (A := fun _ : ℕ => ℕ) n)).prod
      (hU.isOpen (mem_range_self n))
  refine ⟨(⋃ n, V n)ᶜ, (isOpen_iUnion hv).isClosed_compl, ?_⟩
  intro D hD
  let c : Baire := fun n => if U n ⊆ Dᶜ then 1 else 0
  refine ⟨c, fun q => ?_⟩
  have hu : q ∈ Dᶜ ↔ ∃ n, q ∈ U n ∧ U n ⊆ Dᶜ := by
    constructor
    · intro hq
      obtain ⟨_, ⟨n, rfl⟩, hqn, hsub⟩ := hU.exists_subset_of_mem_open hq hD.isOpen_compl
      exact ⟨n, hqn, hsub⟩
    · rintro ⟨n, hq, hs⟩
      exact hs hq
  have he : (c,q) ∈ ⋃ n, V n ↔ q ∈ Dᶜ := by
    simp only [mem_iUnion, V, mem_prod, mem_ofPred_eq, c, ite_eq_left_iff, zero_ne_one,
      imp_false, not_not, hu, and_comm]
  simpa only [mem_compl_iff, not_not] using not_congr he

lemma closedProjection (D : Set Baire) (hD : AnalyticSet D) :
    ∃ C : Set (Baire × Baire), IsClosed C ∧ ∀ x, x ∈ D ↔ ∃ y : Baire, (x,y) ∈ C := by
  by_cases h : D = ∅
  · subst D
    exact ⟨∅, isClosed_empty, by simp⟩
  obtain ⟨Z, tZ, hZ, f, hf, hr⟩ := analyticSet_iff_exists_polishSpace_range.mp hD
  have : Nonempty Z := by
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
    rw [← hr] at hx
    exact ⟨hx.choose⟩
  obtain ⟨g, hg, hgs⟩ := PolishSpace.exists_nat_nat_continuous_surjective Z
  have hh : range (f ∘ g) = D := (hgs.range_comp f).trans hr
  refine ⟨{p | (f ∘ g) p.2 = p.1}, isClosed_eq ((hf.comp hg).comp continuous_snd) continuous_fst, ?_⟩
  intro x
  rw [← hh]
  rfl

lemma notAllProjections : ¬ (∀ C : Set (Baire × Baire), IsClosed C →
    @MeasurableSet Baire (borel Baire) {a | ∃ x : Baire, (a,x) ∈ C}) := by
  intro h
  let M : MeasurableSpace Baire := borel Baire
  have : BorelSpace Baire := ⟨rfl⟩
  obtain ⟨C, hC, hu⟩ := universalClosed
  let F : Baire × Baire → Baire × (Baire × Baire) := fun p => (p.1,p)
  let A : Set Baire := {a | ∃ x : Baire, (a,x) ∈ F ⁻¹' C}
  have ha : MeasurableSet A := h _ (hC.preimage (continuous_fst.prodMk continuous_id))
  obtain ⟨D, hD, hd⟩ := closedProjection Aᶜ ha.compl.analyticSet
  obtain ⟨c, hc⟩ := hu D hD
  have he : c ∉ A ↔ c ∈ A := (hd c).trans (exists_congr fun y => (hc (c,y)).symm)
  have hn : c ∉ A := fun hp => (he.mpr hp) hp
  exact hn (he.mp hn)

end OMA.Epi

open OMA.Epi

theorem OMA.solution : type_of% @OMA.S_mo_104582.main := by
  intro h
  apply notAllProjections
  intro C hC
  let M : MeasurableSpace Baire := borel Baire
  have : BorelSpace Baire := ⟨rfl⟩
  obtain ⟨G, hG, he⟩ := liftClosedProjection hC
  convert projectionMeasurable h hG using 1
  ext a
  exact (he a).symm