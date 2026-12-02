import OMAStatements.S_mo_163875

open Set Order TopologicalSpace

namespace OMA.S_mo_163875

lemma extendClosedComplements {X : Type*} [TopologicalSpace X]
    (C : Set (Set X)) (hc : ∀ s ∈ C, IsClosed s)
    (hn : ¬ ∃ D : Set (Set X), D ⊆ C ∧ D.Finite ∧ ⋃₀ D = univ) :
    ∃ F : PFilter (Opens X), F.dual.IsMaximal ∧
      ∀ s (hs : s ∈ C), (⟨sᶜ, (hc s hs).isOpen_compl⟩ : Opens X) ∈ F := by
  let S : Set (Opens X) := {U | ∃ D : Set (Set X), D ⊆ C ∧ D.Finite ∧ (⋃₀ D)ᶜ ⊆ (U : Set X)}
  have hS : IsPFilter S := by
    apply IsPFilter.of_def
    · exact ⟨⊤, ∅, empty_subset C, finite_empty, by simp⟩
    · intro U hU V hV
      obtain ⟨D, hDC, hDf, hDU⟩ := hU
      obtain ⟨E, hEC, hEf, hEV⟩ := hV
      refine ⟨U ⊓ V, ⟨D ∪ E, union_subset hDC hEC, hDf.union hEf, ?_⟩,
        inf_le_left, inf_le_right⟩
      rw [Set.sUnion_union, Set.compl_union, Opens.coe_inf]
      exact Set.inter_subset_inter hDU hEV
    · intro U V huv hU
      obtain ⟨D, hDC, hDf, hDU⟩ := hU
      exact ⟨D, hDC, hDf, hDU.trans huv⟩
  let G := hS.toPFilter
  have hproper : G.dual.IsProper := by
    apply Ideal.isProper_of_notMem (p := OrderDual.toDual (⊥ : Opens X))
    rintro ⟨D, hDC, hDf, hDb⟩
    apply hn
    refine ⟨D, hDC, hDf, Set.eq_univ_of_forall ?_⟩
    intro x
    by_contra hx
    have hxb : x ∈ ((⊥ : Opens X) : Set X) := hDb hx
    simp at hxb
  obtain ⟨J, hGJ, hJ⟩ := hproper.exists_le_maximal
  refine ⟨⟨J⟩, hJ, ?_⟩
  intro s hs
  apply hGJ
  refine ⟨{s}, singleton_subset_iff.mpr hs, finite_singleton s, ?_⟩
  change (⋃₀ ({s} : Set (Set X)))ᶜ ⊆ sᶜ
  simp

lemma finiteAvoidingOpen {X : Type*} [TopologicalSpace X]
    (F : PFilter (Opens X)) (D : Set (Set X)) (hd : D.Finite)
    (hc : ∀ s ∈ D, ∃ U : Opens X, U ∈ F ∧ s = (U : Set X)ᶜ) :
    ∃ U : Opens X, U ∈ F ∧ (U : Set X) ⊆ (⋃₀ D)ᶜ := by
  revert hc
  refine Set.Finite.induction_on (motive := fun E _ =>
    (∀ s ∈ E, ∃ U : Opens X, U ∈ F ∧ s = (U : Set X)ᶜ) →
      ∃ U : Opens X, U ∈ F ∧ (U : Set X) ⊆ (⋃₀ E)ᶜ) D hd ?_ ?_
  · intro _
    exact ⟨⊤, PFilter.top_mem, by simp⟩
  · intro s E _ _ ih hE
    obtain ⟨U, hU, hsU⟩ := hE s (mem_insert _ _)
    obtain ⟨V, hV, hVE⟩ := ih (fun t ht => hE t (mem_insert_of_mem _ ht))
    refine ⟨U ⊓ V, PFilter.inf_mem hU hV, ?_⟩
    rw [Set.sUnion_insert, Set.compl_union, Opens.coe_inf, hsU, compl_compl]
    exact Set.inter_subset_inter Subset.rfl hVE

end OMA.S_mo_163875

open OMA.S_mo_163875

theorem OMA.solution : type_of% @OMA.S_mo_163875.main := by
  classical
  intro X _
  constructor
  · intro h C hc hcover
    by_contra hn
    obtain ⟨F, hF, hCF⟩ := extendClosedComplements C hc hn
    obtain ⟨x, hx⟩ := h F hF
    have hxC : x ∈ ⋃₀ C := by rw [hcover]; exact mem_univ _
    obtain ⟨s, hs, hxs⟩ := mem_sUnion.mp hxC
    exact (hx _ (hCF s hs)) hxs
  · intro h F hF
    by_contra hn
    push Not at hn
    let C : Set (Set X) := {s | ∃ U : Opens X, U ∈ F ∧ s = (U : Set X)ᶜ}
    have hc : ∀ s ∈ C, IsClosed s := by
      rintro s ⟨U, _, rfl⟩
      exact U.isOpen.isClosed_compl
    have hcover : ⋃₀ C = univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨U, hU, hx⟩ := hn x
      exact mem_sUnion.mpr ⟨(U : Set X)ᶜ, ⟨U, hU, rfl⟩, hx⟩
    obtain ⟨D, hDC, hDf, hDu⟩ := h C hc hcover
    obtain ⟨U, hU, hUle⟩ := finiteAvoidingOpen F D hDf (fun s hs => hDC hs)
    have hUb : U = ⊥ := by
      apply le_antisymm ?_ bot_le
      change (U : Set X) ⊆ (∅ : Set X)
      simpa [hDu] using hUle
    rw [hUb] at hU
    exact hF.toIsProper.top_notMem hU
