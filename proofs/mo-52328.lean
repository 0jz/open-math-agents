import OMAStatements.S_mo_52328
import Mathlib

open FirstOrder FirstOrder.Language in
theorem OMA.solution : type_of% @OMA.S_mo_52328.main := by
  intro L inst T _ _
  classical
  constructor
  · rintro ⟨A, hTA, hsat, e, rfl⟩
    exact ⟨{e}, fun F W hF => ⟨e, Finset.mem_singleton_self e, hF.trans hTA,
      hsat.mono Set.inter_subset_left⟩⟩
  · rintro ⟨C, hC⟩
    by_contra hne
    have key : ∀ e : Nat.Partrec.Code, ∃ Fe We : Finset L.Sentence, (↑Fe : L.Theory) ⊆ T ∧
        ¬ ((↑Fe : L.Theory) ⊆ OMA.S_mo_52328.listed e ∧
          ((OMA.S_mo_52328.listed e : L.Theory) ∩ ↑We).IsSatisfiable) := by
      intro e
      by_cases hT : T ⊆ OMA.S_mo_52328.listed e
      · have hunsat : ¬ (OMA.S_mo_52328.listed e : L.Theory).IsSatisfiable :=
          fun hs => hne ⟨_, hT, hs, e, rfl⟩
        rw [Theory.isSatisfiable_iff_isFinitelySatisfiable] at hunsat
        unfold Theory.IsFinitelySatisfiable at hunsat
        simp only [not_forall] at hunsat
        obtain ⟨T0, hT0, hT0unsat⟩ := hunsat
        refine ⟨∅, T0, by simp, fun h => hT0unsat (h.2.mono ?_)⟩
        exact fun p hp => ⟨hT0 hp, hp⟩
      · obtain ⟨p, hpT, hp⟩ := Set.not_subset.1 hT
        refine ⟨{p}, ∅, by simpa using hpT, fun h => hp (h.1 (by simp))⟩
    choose Fe We h1 h2 using key
    obtain ⟨e, heC, hF, hW⟩ := hC (C.biUnion Fe) (C.biUnion We) (by
      intro p hp
      rw [Finset.mem_coe, Finset.mem_biUnion] at hp
      obtain ⟨e, _, hpe⟩ := hp
      exact h1 e (Finset.mem_coe.2 hpe))
    refine h2 e ⟨fun p hp => hF ?_, hW.mono ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨e, heC, Finset.mem_coe.1 hp⟩)
    · exact fun p hp =>
        ⟨hp.1, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨e, heC, Finset.mem_coe.1 hp.2⟩)⟩
