import OMAStatements.S_mo_72411

open SimpleGraph Finset

namespace OMA.P_mo_72411

theorem ramsey (i : ℕ) : ∀ (j : ℕ) {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset V), (i + j).choose i ≤ s.card →
    (∃ t ⊆ s, G.IsNClique (i + 1) t) ∨ (∃ t ⊆ s, Gᶜ.IsNClique (j + 1) t) := by
  induction i with
  | zero =>
    intro j V _ G _ s hs
    simp only [zero_add, Nat.choose_zero_right] at hs
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hs
    exact Or.inl ⟨{v}, Finset.singleton_subset_iff.mpr hv, isNClique_one.mpr ⟨v, rfl⟩⟩
  | succ i ih =>
    intro j
    induction j with
    | zero =>
      intro V _ G _ s hs
      simp only [add_zero, Nat.choose_self] at hs
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hs
      exact Or.inr ⟨{v}, Finset.singleton_subset_iff.mpr hv, isNClique_one.mpr ⟨v, rfl⟩⟩
    | succ j ihj =>
      intro V _ G _ s hs
      have hc : (i + 1 + (j + 1)).choose (i + 1) =
          (i + (j + 1)).choose i + (i + 1 + j).choose (i + 1) := by
        rw [show i + 1 + (j + 1) = (i + (j + 1)) + 1 by omega, Nat.choose_succ_succ,
          show i + (j + 1) = i + 1 + j by omega]
      have hA : 1 ≤ (i + (j + 1)).choose i := Nat.choose_pos (by omega)
      obtain ⟨v, hv⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
      have hNM : ((s.erase v).filter (G.Adj v)).card +
          ((s.erase v).filter (fun w => ¬ G.Adj v w)).card = s.card - 1 := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
      have hNs : (s.erase v).filter (G.Adj v) ⊆ s :=
        fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
      have hMs : (s.erase v).filter (fun w => ¬ G.Adj v w) ⊆ s :=
        fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
      by_cases hcase : (i + (j + 1)).choose i ≤ ((s.erase v).filter (G.Adj v)).card
      · rcases ih (j + 1) G _ hcase with ⟨t, ht, htc⟩ | ⟨t, ht, htc⟩
        · left
          refine ⟨insert v t, Finset.insert_subset hv (ht.trans hNs), ?_⟩
          exact htc.insert fun b hb => (Finset.mem_filter.mp (ht hb)).2
        · right
          exact ⟨t, ht.trans hNs, htc⟩
      · have hcase' : (i + 1 + j).choose (i + 1) ≤
            ((s.erase v).filter (fun w => ¬ G.Adj v w)).card := by omega
        rcases ihj G _ hcase' with ⟨t, ht, htc⟩ | ⟨t, ht, htc⟩
        · left
          exact ⟨t, ht.trans hMs, htc⟩
        · right
          refine ⟨insert v t, Finset.insert_subset hv (ht.trans hMs), ?_⟩
          refine htc.insert fun b hb => ?_
          have hb' := Finset.mem_filter.mp (ht hb)
          rw [compl_adj]
          exact ⟨fun h => (Finset.ne_of_mem_erase hb'.1) h.symm, hb'.2⟩

theorem count_le (i j m : ℕ) : OMA.S_mo_72411.count i j m ≤ 2 ^ m.choose 2 := by
  classical
  unfold OMA.S_mo_72411.count
  have hinj : Function.Injective (fun G : SimpleGraph (Fin m) =>
      {e : {e : Sym2 (Fin m) // ¬ e.IsDiag} | (e : Sym2 (Fin m)) ∈ G.edgeSet}) := by
    intro G H hGH
    apply SimpleGraph.edgeSet_injective
    ext e
    by_cases he : e.IsDiag
    · constructor <;> intro h
      · exact absurd he (G.not_isDiag_of_mem_edgeSet h)
      · exact absurd he (H.not_isDiag_of_mem_edgeSet h)
    · have := congrArg (fun S => (⟨e, he⟩ : {e : Sym2 (Fin m) // ¬ e.IsDiag}) ∈ S) hGH
      exact Iff.of_eq this
  calc _ ≤ (Set.univ : Set (SimpleGraph (Fin m))).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _)
    _ = Nat.card (SimpleGraph (Fin m)) := by rw [Set.ncard_univ]
    _ ≤ Nat.card (Set {e : Sym2 (Fin m) // ¬ e.IsDiag}) :=
        Nat.card_le_card_of_injective _ hinj
    _ = 2 ^ m.choose 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card,
        Sym2.natCard_subtype_not_diag, Nat.card_fin]

end OMA.P_mo_72411

open OMA.P_mo_72411 in
theorem OMA.solution : type_of% @OMA.S_mo_72411.main := by
  classical
  intro i j R
  have h1 : ∀ n ≥ R, OMA.S_mo_72411.count i j n = 0 := by
    intro n hn
    unfold OMA.S_mo_72411.count
    rw [Set.ncard_eq_zero]
    ext G
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, hG, -, hGc⟩
    rcases ramsey i j G Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]; exact hn)
      with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
    · exact hG t ht
    · exact hGc t ht
  refine ⟨h1, ?_⟩
  rw [tsum_eq_sum (s := Finset.range (R - 1)) (fun n hn => h1 (n + 1) (by
    rw [Finset.mem_range] at hn
    omega))]
  apply Finset.sum_le_sum
  intro n _
  exact count_le i j (n + 1)
