import OMAReductions.R_opg_diagonal_ramsey_numbers_R1

open Finset SimpleGraph Filter Topology

-- The ordinary finite Ramsey recurrence is enough here. A power of two
-- avoids the sharper binomial bound, which plays no role in positivity.
private theorem ramseyAux {V : Type} [DecidableEq V] (G : SimpleGraph V) :
    ∀ n s t : ℕ, s + t = n → ∀ A : Finset V, 2 ^ n ≤ A.card →
      (∃ B ⊆ A, G.IsNClique s B) ∨ (∃ B ⊆ A, Gᶜ.IsNClique t B) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s t hst A hA
    cases s with
    | zero => exact Or.inl ⟨∅, empty_subset _, by simp⟩
    | succ s =>
      cases t with
      | zero => exact Or.inr ⟨∅, empty_subset _, by simp⟩
      | succ t =>
        have hApos : 0 < A.card := (pow_pos (by decide : 0 < (2 : ℕ)) n).trans_le hA
        obtain ⟨v, hv⟩ := card_pos.mp hApos
        let U := A.erase v
        let R := U.filter (G.Adj v)
        let B := U.filter (fun w => ¬ G.Adj v w)
        have hsplit : R.card + B.card = U.card := card_filter_add_card_filter_not (G.Adj v)
        have hsize : U.card = A.card - 1 := card_erase_of_mem hv
        have hpowS : 2 ^ n = 2 * 2 ^ (s + 1 + t) := by
          rw [show n = (s + 1 + t) + 1 by omega, pow_succ, mul_comm]
        have hRA : R ⊆ A := (filter_subset _ _).trans (erase_subset _ _)
        have hBA : B ⊆ A := (filter_subset _ _).trans (erase_subset _ _)
        by_cases hR : 2 ^ (s + 1 + t) ≤ R.card
        · have hR' : 2 ^ (s + (t + 1)) ≤ R.card := by
            simpa only [show s + (t + 1) = s + 1 + t by omega] using hR
          rcases ih (s + (t + 1)) (by omega) s (t + 1) rfl R hR' with
            ⟨T, hT, hcl⟩ | ⟨T, hT, hcl⟩
          · refine Or.inl ⟨insert v T, insert_subset hv (hT.trans hRA), hcl.insert ?_⟩
            intro w hw
            exact (mem_filter.mp (hT hw)).2
          · exact Or.inr ⟨T, hT.trans hRA, hcl⟩
        · have hB : 2 ^ ((s + 1) + t) ≤ B.card := by omega
          rcases ih ((s + 1) + t) (by omega) (s + 1) t rfl B hB with
            ⟨T, hT, hcl⟩ | ⟨T, hT, hcl⟩
          · exact Or.inl ⟨T, hT.trans hBA, hcl⟩
          · refine Or.inr ⟨insert v T, insert_subset hv (hT.trans hBA), hcl.insert ?_⟩
            intro w hw
            obtain ⟨hmem, hnadj⟩ := mem_filter.mp (hT hw)
            exact (G.compl_adj v w).mpr ⟨(ne_of_mem_erase hmem).symm, hnadj⟩

private theorem cliqueCopy {m k : ℕ} {G : SimpleGraph (Fin m)}
    {A : Finset (Fin m)} (hA : G.IsNClique k A) : (⊤ : SimpleGraph (Fin k)).IsContained G := by
  classical
  let e : Fin k ≃ A := (Fintype.equivFinOfCardEq (by simpa using hA.card_eq)).symm
  refine ⟨⟨⟨fun i => (e i).val, ?_⟩, ?_⟩⟩
  · intro i j hij
    have hn : i ≠ j := hij
    exact hA.isClique (e i).property (e j).property (fun h => hn (e.injective (Subtype.ext h)))
  · intro i j he
    exact e.injective (Subtype.ext he)

open OMA.S_opg_diagonal_ramsey_numbers in
private theorem diagonalPos {k : ℕ} (hk : 0 < k) : 0 < diagonalRamsey k := by
  classical
  let S := {N : ℕ | ∀ G : SimpleGraph (Fin N),
    (⊤ : SimpleGraph (Fin k)).IsContained G ∨ (⊤ : SimpleGraph (Fin k)).IsContained Gᶜ}
  have hne : S.Nonempty := by
    refine ⟨2 ^ (k + k), ?_⟩
    intro G
    rcases ramseyAux G (k + k) k k rfl univ (by simp) with
      ⟨A, _, hA⟩ | ⟨A, _, hA⟩
    · exact Or.inl (cliqueCopy hA)
    · exact Or.inr (cliqueCopy hA)
  change 0 < sInf S
  by_contra! hzero
  have hz : sInf S = 0 := by omega
  have hmem := Nat.sInf_mem hne
  rw [hz] at hmem
  have q := hmem (⊥ : SimpleGraph (Fin 0))
  cases q with
  | inl h =>
    obtain ⟨f⟩ := h
    exact Fin.elim0 (f ⟨0, hk⟩)
  | inr h =>
    obtain ⟨f⟩ := h
    exact Fin.elim0 (f ⟨0, hk⟩)

open OMA.S_opg_diagonal_ramsey_numbers in
theorem OMA.solution : OMA.R_opg_diagonal_ramsey_numbers_R1.H1 := by
  intro h
  let u : ℕ → ℝ := fun k => Real.log (diagonalRamsey k : ℝ) / (k : ℝ)
  have hc : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h m
    refine ⟨N, fun j hj k hk => ?_⟩
    rw [Real.dist_eq]
    exact (hN j k hj hk).trans_lt hm
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨Real.exp L, (Real.continuous_exp.continuousAt.tendsto.comp hL).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hp : (0 : ℝ) < diagonalRamsey k := by exact_mod_cast diagonalPos (by omega : 0 < k)
  change Real.exp (Real.log (diagonalRamsey k : ℝ) / (k : ℝ)) =
    (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))
  rw [Real.rpow_def_of_pos hp, div_eq_mul_inv, one_div]
