import OMAStatements.S_mo_369051
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369051.main := by
  intro n k E hE
  constructor
  · intro i
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have : E.filter (fun e => i ∈ e) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro e he hi
        have := hE e he
        rw [hk, Finset.card_eq_zero] at this
        simp [this] at hi
      rw [this]; simp
    · have hcard : ((Finset.univ.erase i).powersetCard (k - 1)).card = (n - 1).choose (k - 1) := by
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      rw [← hcard]
      apply Finset.card_le_card_of_injOn (fun e => e.erase i)
      · intro e he
        simp only [Finset.coe_filter] at he
        simp only [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase _ (Finset.subset_univ _), ?_⟩
        rw [Finset.card_erase_of_mem he.2, hE e he.1]
      · intro e he f hf hef
        simp only [Finset.coe_filter] at he hf
        exact Finset.erase_injOn' i he.2 hf.2 hef
  · have : ∑ i : Fin n, (E.filter (fun e => i ∈ e)).card = ∑ e ∈ E, e.card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.card_filter]
      congr 1
      ext x; simp
    rw [this, Finset.sum_congr rfl hE]
    simp
