import OMAStatements.S_mo_143272
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_143272.main := by
  intro F _ a b
  constructor
  · rw [Matrix.charpoly_diagonal]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [map_add, map_mul]
    ring
  · unfold discrim
    ring
