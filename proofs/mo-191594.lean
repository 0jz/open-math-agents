import OMAStatements.S_mo_191594
import Mathlib

theorem OMA.W230.aux.{u, v} : ∀ (G : Type u) (X : Type v) [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G]
      [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
      [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
      [MulAction G X] [ContinuousSMul G X] [TotallyDisconnectedSpace X]
      [T2Space (Quotient (MulAction.orbitRel G X))],
      (∀ A : Set X, IsClosed A → A.Nonempty →
        ∃ U : Set X, IsOpen U ∧ (U ∩ A).Nonempty ∧ T2Space ↥(U ∩ A)) →
      TotallyDisconnectedSpace (Quotient (MulAction.orbitRel G X)) := by
  intro G X _ _ _ _ _ _ _ _ _ _ _ _ _ hAH
  rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
  intro y
  by_contra hne
  obtain ⟨y', hy'C, hy'⟩ : ∃ y' ∈ connectedComponent y, y' ≠ y := by
    by_contra hcon
    apply hne
    ext z
    constructor
    · intro hz
      exact by_contra (fun hzy => hcon ⟨z, hz, hzy⟩)
    · intro hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact mem_connectedComponent
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk _
  have hπc : Continuous π := continuous_quotient_mk'
  have hπo : IsOpenMap π := isOpenMap_quotient_mk'_mul
  have hAcl : IsClosed (π ⁻¹' connectedComponent y) := isClosed_connectedComponent.preimage hπc
  obtain ⟨x0, hx0⟩ := Quotient.exists_rep y
  have hx0A : x0 ∈ π ⁻¹' connectedComponent y := by
    show π x0 ∈ connectedComponent y
    have : π x0 = y := hx0
    rw [this]
    exact mem_connectedComponent
  obtain ⟨U, hUo, ⟨w, hwU, hwA⟩, hT2⟩ := hAH (π ⁻¹' connectedComponent y) hAcl ⟨x0, hx0A⟩
  obtain ⟨z, hzC, hz⟩ : ∃ z ∈ connectedComponent y, z ≠ π w := by
    by_cases h : π w = y
    · exact ⟨y', hy'C, by rw [h]; exact hy'⟩
    · exact ⟨y, mem_connectedComponent, Ne.symm h⟩
  have : LocallyCompactSpace ↥(U ∩ π ⁻¹' connectedComponent y) :=
    (hUo.isLocallyClosed.inter hAcl.isLocallyClosed).locallyCompactSpace
  have hopen : IsOpen {p : ↥(U ∩ π ⁻¹' connectedComponent y) | π p.1 ≠ z} :=
    isOpen_ne.preimage (hπc.comp continuous_subtype_val)
  have hmem : (⟨w, hwU, hwA⟩ : ↥(U ∩ π ⁻¹' connectedComponent y)) ∈
      {p : ↥(U ∩ π ⁻¹' connectedComponent y) | π p.1 ≠ z} := Ne.symm hz
  obtain ⟨K, hKc, hwK, hKsub⟩ := exists_compact_subset hopen hmem
  obtain ⟨V', hV'cl, hwV', hV'K⟩ :=
    (loc_compact_Haus_tot_disc_of_zero_dim
      (H := ↥(U ∩ π ⁻¹' connectedComponent y))).exists_subset_of_mem_open hwK isOpen_interior
  have hV'c : IsCompact V' :=
    hKc.of_isClosed_subset hV'cl.isClosed (hV'K.trans interior_subset)
  obtain ⟨O, hOo, hO⟩ := isOpen_induced_iff.mp hV'cl.isOpen
  have hVc : IsCompact (Subtype.val '' V') := hV'c.image continuous_subtype_val
  have hπVc : IsClosed (π '' (Subtype.val '' V')) := (hVc.image hπc).isClosed
  have hVeq : π '' (Subtype.val '' V') = connectedComponent y ∩ π '' (O ∩ U) := by
    ext c
    constructor
    · rintro ⟨_, ⟨⟨p, hpU, hpA⟩, hpV, rfl⟩, rfl⟩
      refine ⟨hpA, p, ⟨?_, hpU⟩, rfl⟩
      rw [← hO] at hpV
      exact hpV
    · rintro ⟨hc, p, ⟨hpO, hpU⟩, rfl⟩
      refine ⟨p, ⟨⟨p, hpU, hc⟩, ?_, rfl⟩, rfl⟩
      rw [← hO]
      exact hpO
  have hpre : IsPreconnected (connectedComponent y) := isPreconnected_connectedComponent
  have hwin : π w ∈ π '' (Subtype.val '' V') := ⟨w, ⟨⟨w, hwU, hwA⟩, hwV', rfl⟩, rfl⟩
  obtain ⟨c, hcC, hc1, hc2⟩ := hpre (π '' (O ∩ U)) (π '' (Subtype.val '' V'))ᶜ
    (hπo _ (hOo.inter hUo)) hπVc.isOpen_compl
    (by
      intro c hc
      by_cases h : c ∈ π '' (Subtype.val '' V')
      · left
        rw [hVeq] at h
        exact h.2
      · right
        exact h)
    ⟨π w, hwA, by rw [hVeq] at hwin; exact hwin.2⟩
    ⟨z, hzC, by
      rintro ⟨_, ⟨p, hpV, rfl⟩, hpz⟩
      exact hKsub (interior_subset (hV'K hpV)) hpz⟩
  exact hc2 (by rw [hVeq]; exact ⟨hcC, hc1⟩)

theorem OMA.solution : type_of% @OMA.S_mo_191594.main := OMA.W230.aux

