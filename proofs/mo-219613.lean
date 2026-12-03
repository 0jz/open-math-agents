import OMAStatements.S_mo_219613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219613.main := by
  intro G _ _ hcard H hindex
  have hnormal : H.Normal := H.normal_of_index_eq_two hindex
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H hnormal with hbot | htop
  · have hidx : H.index = Nat.card G := by
      rw [hbot]
      exact Subgroup.index_bot
    have hc : Nat.card G = 2 := by
      calc
        Nat.card G = H.index := hidx.symm
        _ = 2 := hindex
    exact hcard hc
  · have : H.index = 1 := by simpa [htop]
    omega
