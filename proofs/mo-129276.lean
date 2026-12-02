import OMAStatements.S_mo_129276
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129276.main := by
  intro n
  set s : ℝ := (2 : ℝ) ^ n with hsdef
  have hs : 0 < s := zpow_pos two_pos n
  set N : ℤ := ⌊Real.pi * s⌋ with hN
  have hN0 : 0 ≤ N := Int.floor_nonneg.mpr (by positivity)
  have h1 : {i : ℤ | (Set.Ico ((i : ℝ) / s) (((i : ℝ) + 1) / s) ∩
        Set.Icc 0 Real.pi).Nonempty} = ((Finset.Icc 0 N : Finset ℤ) : Set ℤ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, hx3, hx4⟩
      have a1 : (i : ℝ) ≤ Real.pi * s := by
        have := (div_le_iff₀ hs).mp (hx1.trans hx4); linarith
      have a2 : (-1 : ℝ) < i := by
        have := (lt_div_iff₀ hs).mp (lt_of_le_of_lt hx3 hx2); linarith
      refine ⟨?_, Int.le_floor.mpr a1⟩
      have : (-1 : ℤ) < i := by exact_mod_cast a2
      omega
    · rintro ⟨h0, hi⟩
      have a1 : (i : ℝ) ≤ Real.pi * s := (Int.le_floor.mp hi)
      have h0' : (0 : ℝ) ≤ i := by exact_mod_cast h0
      refine ⟨(i : ℝ) / s, ⟨le_rfl, ?_⟩, by positivity, ?_⟩
      · exact div_lt_div_of_pos_right (by linarith) hs
      · rw [div_le_iff₀ hs]; linarith
  have h2 : {i : ℤ | Set.Ico ((i : ℝ) / s) (((i : ℝ) + 1) / s) ⊆
        Set.Icc 0 Real.pi} = ((Finset.Ico 0 N : Finset ℤ) : Set ℤ) := by
    ext i
    have hlt : (i : ℝ) / s < ((i : ℝ) + 1) / s := div_lt_div_of_pos_right (by linarith) hs
    simp only [Set.mem_ofPred_eq, Finset.coe_Ico, Set.mem_Ico]
    constructor
    · intro H
      have a : 0 ≤ (i : ℝ) / s := (H ⟨le_rfl, hlt⟩).1
      have b : ((i : ℝ) + 1) / s ≤ Real.pi := by
        by_contra hc
        rw [not_le] at hc
        have hm : max ((i : ℝ) / s) ((Real.pi + ((i : ℝ) + 1) / s) / 2) ∈
            Set.Ico ((i : ℝ) / s) (((i : ℝ) + 1) / s) :=
          ⟨le_max_left _ _, max_lt hlt (by linarith)⟩
        have := (H hm).2
        have := le_max_right ((i : ℝ) / s) ((Real.pi + ((i : ℝ) + 1) / s) / 2)
        linarith
      have a1 : (0 : ℝ) ≤ i := by
        have := (le_div_iff₀ hs).mp a; linarith
      have a2 : (i : ℝ) + 1 ≤ Real.pi * s := by
        have := (div_le_iff₀ hs).mp b; linarith
      have a3 : ((i + 1 : ℤ) : ℝ) ≤ Real.pi * s := by push_cast; exact a2
      have := Int.le_floor.mpr a3
      exact ⟨by exact_mod_cast a1, by omega⟩
    · rintro ⟨a, b⟩
      have a3 : ((i + 1 : ℤ) : ℝ) ≤ Real.pi * s := Int.le_floor.mp (by omega)
      push_cast at a3
      have h0' : (0 : ℝ) ≤ i := by exact_mod_cast a
      have hb : ((i : ℝ) + 1) / s ≤ Real.pi := by rw [div_le_iff₀ hs]; linarith
      have ha : 0 ≤ (i : ℝ) / s := by positivity
      rintro x ⟨hx1, hx2⟩
      exact ⟨ha.trans hx1, by linarith⟩
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Int.card_Icc, Int.card_Ico]
  omega
