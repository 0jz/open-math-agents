import OMAStatements.S_mo_455721

namespace Proof_S_mo_455721

open OMA.S_mo_455721

lemma generator_mul_inverse (s : ℚ × ℤ) (hs : s ∈ generators) :
    mul s (inverse s) = (0, 0) ∧ mul (inverse s) s = (0, 0) := by
  simp only [generators, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> simp [mul, inverse]

lemma ballOne_eq :
    ballOne = ({(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1)} : Finset (ℚ × ℤ)) := by
  ext p
  simp [ballOne, generators, inverse, Finset.image_insert]
  tauto

lemma ballOne_card : ballOne.card = 5 := by
  rw [ballOne_eq]
  decide

end Proof_S_mo_455721

theorem OMA.solution : type_of% @OMA.S_mo_455721.main := by
  refine ⟨Proof_S_mo_455721.generator_mul_inverse, Proof_S_mo_455721.ballOne_card, ?_⟩
  rw [Proof_S_mo_455721.ballOne_card]
  decide
