import OMAStatements.S_mo_334729
import Mathlib

open OMA.S_mo_334729

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334729.main) := by
  intro h
  have e := h (ZMod 2) 1
  rw [Nat.card_eq_fintype_card, Nat.card_zmod] at e
  have c : Fintype.card {p : Matrix (Fin 1) (Fin 1) (ZMod 2) × Matrix (Fin 1) (Fin 1) (ZMod 2) // p.1 * p.2 = 0} = 3 := by decide
  rw [c] at e
  revert e
  decide
