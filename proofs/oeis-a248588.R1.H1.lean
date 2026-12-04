import OMAReductions.R_oeis_a248588_R1
import Mathlib

-- Step oeis-a248588.R1.H1: an explicit table of witnesses m for n = 1, ..., 100, checked by the kernel.

namespace OMAHelp_a248588
def W : List ℕ := [0, 2, 12, 4, 9, 40, 6, 8, 10, 15, 14, 21, 112, 27, 22, 16, 12, 39, 289, 65, 34, 18, 20, 57, 60, 95, 46, 69, 28, 115, 96, 32, 58, 45, 62, 93, 24, 155, 340, 217, 44, 63, 30, 50, 82, 123, 52, 129, 204, 75, 40, 141, 228, 235, 42, 36, 106, 99, 68, 265, 120, 320, 118, 64, 56, 117, 54, 305, 940, 427, 134, 201, 168, 98, 70, 213, 48, 219, 66, 365, 280, 147, 158, 237, 216, 395, 166, 105, 444, 171, 78, 581, 88, 180, 116, 445, 264, 245, 910, 954, 124]
end OMAHelp_a248588

open OMAHelp_a248588 ArithmeticFunction in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a248588_R1.H1 := by
  have key : ∀ n < 101, 0 < n → 0 < W.getD n 0 ∧
      W.getD n 0 + n ∣ ∑ d ∈ (W.getD n 0).divisors, d := by
    decide +kernel
  intro n hn h0
  obtain ⟨a, b⟩ := key n (by omega) h0
  refine ⟨W.getD n 0, a, ?_⟩
  rw [sigma_one_apply]
  exact b
