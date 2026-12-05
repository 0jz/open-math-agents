import OMAStatements.S_mo_72411
import Mathlib

/-- Erdos-Szekeres bound: inside any finite vertex set of size at least `C(i+j, i)` there is a
clique of size `i+1` in `G` or a clique of size `j+1` in the complement. -/
theorem OMA.ramsey_aux_72411 {V : Type*} (G : SimpleGraph V) :
    ∀ (i j : ℕ) (s : Finset V), (i + j).choose i ≤ s.card →
      (∃ t, t ⊆ s ∧ G.IsNClique (i + 1) t) ∨ (∃ t, t ⊆ s ∧ Gᶜ.IsNClique (j + 1) t) := by
  classical
  intro i
  induction i with
  | zero =>
    intro j s h
    have hpos : 0 < s.card := by simpa using h
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    left
    refine ⟨{v}, by simpa using hv, ?_⟩
    rw [zero_add, SimpleGraph.isNClique_one]
    exact ⟨v, rfl⟩
  | succ a iha =>
    intro j
    induction j with
    | zero =>
      intro s h
      have hpos : 0 < s.card := by simpa using h
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      right
      refine ⟨{v}, by simpa using hv, ?_⟩
      rw [zero_add, SimpleGraph.isNClique_one]
      exact ⟨v, rfl⟩
    | succ b ihb =>
      intro s h
      have hch : (a + 1 + (b + 1)).choose (a + 1)
          = (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
        have e1 : a + 1 + (b + 1) = (a + (b + 1)) + 1 := by ring
        have e2 : a + 1 + b = a + (b + 1) := by ring
        rw [e1, e2, Nat.choose_succ_succ]
      have hpos : 0 < (a + 1 + (b + 1)).choose (a + 1) := Nat.choose_pos (by omega)
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le hpos h)
      have hsplit : ((s.erase v).filter (fun w => G.Adj v w)).card
          + ((s.erase v).filter (fun w => ¬ G.Adj v w)).card = s.card - 1 := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
      have hNs : (s.erase v).filter (fun w => G.Adj v w) ⊆ s :=
        (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hMs : (s.erase v).filter (fun w => ¬ G.Adj v w) ⊆ s :=
        (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      rcases le_or_gt ((a + (b + 1)).choose a)
          ((s.erase v).filter (fun w => G.Adj v w)).card with h1 | h1
      · rcases iha (b + 1) _ h1 with ⟨t, ht, hc⟩ | ⟨t, ht, hc⟩
        · left
          refine ⟨insert v t, Finset.insert_subset hv (ht.trans hNs), hc.insert ?_⟩
          intro w hw
          have hw' := ht hw
          rw [Finset.mem_filter] at hw'
          exact hw'.2
        · right
          exact ⟨t, ht.trans hNs, hc⟩
      · have h2 : (a + 1 + b).choose (a + 1)
            ≤ ((s.erase v).filter (fun w => ¬ G.Adj v w)).card := by omega
        rcases ihb _ h2 with ⟨t, ht, hc⟩ | ⟨t, ht, hc⟩
        · left
          exact ⟨t, ht.trans hMs, hc⟩
        · right
          refine ⟨insert v t, Finset.insert_subset hv (ht.trans hMs), hc.insert ?_⟩
          intro w hw
          have hw' := ht hw
          rw [Finset.mem_filter, Finset.mem_erase] at hw'
          rw [SimpleGraph.compl_adj]
          exact ⟨fun e => hw'.1.1 e.symm, hw'.2⟩

/-- Any set of simple graphs on `Fin m` has at most `2 ^ C(m, 2)` elements. -/
theorem OMA.card_graphs_le_72411 (m : ℕ) (S : Set (SimpleGraph (Fin m))) :
    S.ncard ≤ 2 ^ m.choose 2 := by
  classical
  have h1 : S.ncard ≤
      (((⊤ : SimpleGraph (Fin m)).edgeFinset.powerset : Finset (Finset (Sym2 (Fin m)))) :
        Set (Finset (Sym2 (Fin m)))).ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun G : SimpleGraph (Fin m) => G.edgeFinset)
    · intro G _
      rw [Finset.mem_coe, Finset.mem_powerset, SimpleGraph.edgeFinset_subset_edgeFinset]
      exact le_top
    · intro G _ H _ h
      exact SimpleGraph.edgeFinset_inj.mp h
  rw [Set.ncard_coe_finset, Finset.card_powerset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at h1
  simpa using h1

theorem OMA.solution : type_of% @OMA.S_mo_72411.main := by
  intro i j R
  have hzero : ∀ n ≥ (i + j).choose i, OMA.S_mo_72411.count i j n = 0 := by
    intro n hn
    unfold OMA.S_mo_72411.count
    have hempty : {G : SimpleGraph (Fin n) |
        (∃ s, G.IsNClique i s) ∧ G.CliqueFree (i + 1) ∧
          (∃ t, Gᶜ.IsNClique j t) ∧ Gᶜ.CliqueFree (j + 1)} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro G ⟨-, h1, -, h2⟩
      rcases OMA.ramsey_aux_72411 G i j Finset.univ (by simpa using hn) with
        ⟨t, -, ht⟩ | ⟨t, -, ht⟩
      · exact h1 t ht
      · exact h2 t ht
    rw [hempty, Set.ncard_empty]
  refine ⟨hzero, ?_⟩
  have hRpos : 0 < (i + j).choose i := Nat.choose_pos (by omega)
  rw [tsum_eq_sum (s := Finset.range (R - 1))]
  · apply Finset.sum_le_sum
    intro n _
    exact OMA.card_graphs_le_72411 (n + 1) _
  · intro n hn
    apply hzero
    rw [Finset.mem_range] at hn
    have hR : R = (i + j).choose i := rfl
    omega
