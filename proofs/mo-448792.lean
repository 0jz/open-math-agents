import OMAStatements.S_mo_448792
import Mathlib

namespace W264M448
open OMA.S_mo_448792

theorem l00 : ∀ b c d : GF9, mul9 (0, 0) d - mul9 b c ≠ 0 → ¬ HasType136 (mob (0, 0) b c d) := by
  unfold HasType136; decide +kernel

theorem l01 : ∀ b c d : GF9, mul9 (0, 1) d - mul9 b c ≠ 0 → ¬ HasType136 (mob (0, 1) b c d) := by
  unfold HasType136; decide +kernel

theorem l02 : ∀ b c d : GF9, mul9 (0, 2) d - mul9 b c ≠ 0 → ¬ HasType136 (mob (0, 2) b c d) := by
  unfold HasType136; decide +kernel

theorem l10 : ∀ b c d : GF9, mul9 (1, 0) d - mul9 b c ≠ 0 → ¬ HasType136 (mob (1, 0) b c d) := by
  unfold HasType136; decide +kernel

theorem l11 : ∀ b c d : GF9, mul9 (1, 1) d - mul9 b c ≠ 0 → ¬ HasType136 (mob (1, 1) b c d) := by
  unfold HasType136; decide +kernel

theorem l12 : ∀ b c d : GF9, mul9 (1, 2) d - mul9 b c ≠ 0 → ¬ HasType136 (mob (1, 2) b c d) := by
  unfold HasType136; decide +kernel

theorem l20 : ∀ b c d : GF9, mul9 (2, 0) d - mul9 b c ≠ 0 → ¬ HasType136 (mob (2, 0) b c d) := by
  unfold HasType136; decide +kernel

theorem l21 : ∀ b c d : GF9, mul9 (2, 1) d - mul9 b c ≠ 0 → ¬ HasType136 (mob (2, 1) b c d) := by
  unfold HasType136; decide +kernel

theorem l22 : ∀ b c d : GF9, mul9 (2, 2) d - mul9 b c ≠ 0 → ¬ HasType136 (mob (2, 2) b c d) := by
  unfold HasType136; decide +kernel

end W264M448

theorem OMA.solution : type_of% @OMA.S_mo_448792.main := by
  refine ⟨by unfold OMA.S_mo_448792.HasType136; decide +kernel, ?_⟩
  rintro ⟨x, y⟩
  fin_cases x <;> fin_cases y
  exacts [W264M448.l00, W264M448.l01, W264M448.l02, W264M448.l10, W264M448.l11, W264M448.l12, W264M448.l20, W264M448.l21, W264M448.l22]
