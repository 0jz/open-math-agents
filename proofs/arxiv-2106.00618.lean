import OMAStatements.S_arxiv_2106_00618
import Mathlib

open OMA.S_arxiv_2106_00618 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_00618.main := by
  intro S hS
  have hind : Topology.IsInducing (fun v : S => v.val.val) :=
    Topology.IsInducing.comp
      (⟨rfl⟩ : Topology.IsInducing (Subtype.val : FreeUltrafilter → Ultrafilter ℕ))
      (Topology.IsInducing.subtypeVal (t := S))
  constructor
  · rintro ⟨A, hA, hdisj⟩
    rw [discreteTopology_iff_isOpen_singleton]
    intro u
    have hopen : IsOpen ((fun v : S => v.val.val) ⁻¹' {w : Ultrafilter ℕ | A u ∈ w}) :=
      (ultrafilter_isOpen_basic (A u)).preimage hind.continuous
    convert hopen using 1
    ext v
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · rintro rfl; exact hA v
    · intro hv
      by_contra hne
      have hd := hdisj hne
      have h2 : A v ∩ A u ∈ (v.val.val : Filter ℕ) := Filter.inter_mem (hA v) hv
      rw [Set.disjoint_iff_inter_eq_empty.mp hd] at h2
      exact Ultrafilter.empty_notMem h2
  · intro hdisc
    have hB : ∀ u : S, ∃ B : Set ℕ, B ∈ u.val.val ∧ ∀ v : S, B ∈ v.val.val → v = u := by
      intro u
      have h1 : IsOpen ({u} : Set S) := isOpen_discrete _
      obtain ⟨W, hW, hWeq⟩ := hind.isOpen_iff.mp h1
      have huW : u.val.val ∈ W := by
        have h3 : u ∈ (fun v : S => v.val.val) ⁻¹' W := by rw [hWeq]; rfl
        exact h3
      obtain ⟨V, ⟨B, rfl⟩, huV, hVW⟩ :=
        ultrafilterBasis_is_basis.exists_subset_of_mem_open huW hW
      refine ⟨B, huV, fun v hv => ?_⟩
      have h4 : v ∈ (fun v : S => v.val.val) ⁻¹' W := hVW hv
      rw [hWeq] at h4
      exact h4
    choose B hB1 hB2 using hB
    have : Countable S := hS.to_subtype
    obtain ⟨e, he⟩ := Countable.exists_injective_nat S
    have hfin : ∀ u : S, {v : S | e v < e u}.Finite := fun u =>
      (Set.finite_Iio (e u)).preimage he.injOn
    refine ⟨fun u => B u ∩ ⋂ v ∈ {v : S | e v < e u}, (B v)ᶜ, ?_, ?_⟩
    · intro u
      show B u ∩ ⋂ v ∈ {v : S | e v < e u}, (B v)ᶜ ∈ (u.val.val : Filter ℕ)
      refine Filter.inter_mem (hB1 u) ((Filter.biInter_mem (hfin u)).mpr ?_)
      intro v hv
      rw [Set.mem_setOf_eq] at hv
      apply Ultrafilter.compl_mem_iff_notMem.mpr
      intro hmem
      have h5 := hB2 v u hmem
      rw [h5] at hv
      exact lt_irrefl _ hv
    · intro u v huv
      have hne : e u ≠ e v := fun h => huv (he h)
      refine Set.disjoint_left.mpr ?_
      rcases lt_or_gt_of_ne hne with h | h
      · rintro x ⟨hxu, _⟩ ⟨_, hxv⟩
        exact Set.mem_iInter₂.mp hxv u h hxu
      · rintro x ⟨_, hxu⟩ ⟨hxv, _⟩
        exact Set.mem_iInter₂.mp hxu v h hxv
