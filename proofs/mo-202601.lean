import OMAStatements.S_mo_202601
import Mathlib

theorem OMA.W228.reach (G : Type) [Group G] (a b : {g : G // g ≠ 1})
    (h : (a : G) * b = b * a) : (OMA.S_mo_202601.commGraph G).Reachable a b := by
  by_cases hab : a = b
  · rw [hab]
  · apply SimpleGraph.Adj.reachable
    unfold OMA.S_mo_202601.commGraph
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hab, Or.inl h⟩

theorem OMA.solution : type_of% @OMA.S_mo_202601.main := by
  refine ⟨?_, ?_⟩
  · intro G _ z hz hc
    have key : ∀ a : {g : G // g ≠ 1}, (OMA.S_mo_202601.commGraph G).Reachable a ⟨z, hz⟩ := by
      intro a
      apply OMA.W228.reach
      exact (Subgroup.mem_center_iff.mp hc a.1)
    exact (SimpleGraph.connected_iff _).mpr ⟨fun a b => (key a).trans (key b).symm, ⟨⟨z, hz⟩⟩⟩
  · intro H K _ _ _ _
    obtain ⟨h, hh⟩ := exists_ne (1 : H)
    obtain ⟨k, hk⟩ := exists_ne (1 : K)
    have h1 : ((h, 1) : H × K) ≠ 1 := by
      intro e; exact hh (congrArg Prod.fst e)
    have h2 : ((1, k) : H × K) ≠ 1 := by
      intro e; exact hk (congrArg Prod.snd e)
    have key : ∀ a : {g : H × K // g ≠ 1},
        (OMA.S_mo_202601.commGraph (H × K)).Reachable a ⟨(1, k), h2⟩ := by
      rintro ⟨⟨a, b⟩, hab⟩
      by_cases ha : a = 1
      · subst ha
        have r1 : (OMA.S_mo_202601.commGraph (H × K)).Reachable ⟨(1, b), hab⟩ ⟨(h, 1), h1⟩ := by
          apply OMA.W228.reach
          simp
        have r2 : (OMA.S_mo_202601.commGraph (H × K)).Reachable ⟨(h, 1), h1⟩ ⟨(1, k), h2⟩ := by
          apply OMA.W228.reach
          simp
        exact r1.trans r2
      · have h3 : ((a, 1) : H × K) ≠ 1 := by
          intro e; exact ha (congrArg Prod.fst e)
        have r1 : (OMA.S_mo_202601.commGraph (H × K)).Reachable ⟨(a, b), hab⟩ ⟨(a, 1), h3⟩ := by
          apply OMA.W228.reach
          simp
        have r2 : (OMA.S_mo_202601.commGraph (H × K)).Reachable ⟨(a, 1), h3⟩ ⟨(1, k), h2⟩ := by
          apply OMA.W228.reach
          simp
        exact r1.trans r2
    exact (SimpleGraph.connected_iff _).mpr ⟨fun a b => (key a).trans (key b).symm, ⟨⟨(1, k), h2⟩⟩⟩
