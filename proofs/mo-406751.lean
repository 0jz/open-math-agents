import OMAStatements.S_mo_406751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406751.main := by
  intro n π S
  have e : S.image π = S.map π.toEmbedding := by simp [Finset.map_eq_image]
  rw [Multiset.map_id', e]
  constructor
  · intro h
    apply Finset.val_injective
    simp only [Finset.map_val, Equiv.coe_toEmbedding]
    exact h.symm
  · intro h
    have := congrArg Finset.val h
    simp only [Finset.map_val, Equiv.coe_toEmbedding] at this
    exact this.symm

