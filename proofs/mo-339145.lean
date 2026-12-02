import OMAStatements.S_mo_339145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_339145.main := by
  intro n A x
  have key : ∀ z : Fin n → ℝ, OMA.S_mo_339145.rankOneCost A z =
      OMA.S_mo_339145.rankOneCost (OMA.S_mo_339145.symmetricPart A) z +
        ((∑ i, ∑ j, (A i j) ^ 2) - ∑ i, ∑ j, ((A i j + A j i) / 2) ^ 2) := by
    intro z
    have hsw : ∑ i, ∑ j, z i * z j * A j i = ∑ i, ∑ j, z i * z j * A i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    simp only [OMA.S_mo_339145.rankOneCost, OMA.S_mo_339145.symmetricPart]
    have : ∀ i j, (A i j - z i * z j) ^ 2 = ((A i j + A j i) / 2 - z i * z j) ^ 2 +
        ((A i j) ^ 2 - ((A i j + A j i) / 2) ^ 2) + (z i * z j * A j i - z i * z j * A i j) := by
      intro i j; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsw]; ring
  constructor
  · intro h y
    have := h y
    rw [key x, key y] at this
    linarith
  · intro h y
    have := h y
    rw [key x, key y]
    linarith

