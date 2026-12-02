import OMAStatements.S_mo_103413

namespace OMA.S_mo_103413

abbrev latticeParameter : Quot VietaJump → ℚ :=
  Quot.lift (fun p : RationalSolution =>
    p.val.2.2.2 / (p.val.1 * p.val.2.1 * p.val.2.2.1)) (by
      rintro ⟨⟨x, y, z, t⟩, hp⟩ ⟨⟨a, b, c, s⟩, hq⟩ h
      exact h.2.2.1)

def latticePoint (r : ℚ) : RationalSolution :=
  ⟨(1 - r ^ 2, 1 + r ^ 2, 2, (1 - r ^ 2) * (1 + r ^ 2) * 2 * r), by
    dsimp
    ring⟩

lemma latticeParameter_point (r : ℚ) (hr : 1 < r) :
    latticeParameter (Quot.mk VietaJump (latticePoint r)) = r := by
  change ((1 - r ^ 2) * (1 + r ^ 2) * 2 * r) /
    ((1 - r ^ 2) * (1 + r ^ 2) * 2) = r
  have hr2 : 1 < r ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < r + 1 by linarith)]
  have hx : 1 - r ^ 2 ≠ 0 := by linarith
  have hy : 1 + r ^ 2 ≠ 0 := by positivity
  exact (div_eq_iff (mul_ne_zero (mul_ne_zero hx hy) (by norm_num))).2 (mul_comm _ _)

end OMA.S_mo_103413

open OMA.S_mo_103413

theorem OMA.solution : type_of% @OMA.S_mo_103413.main := by
  apply Infinite.of_injective (fun n : ℕ => Quot.mk VietaJump (latticePoint ((n : ℚ) + 2)))
  intro m n h
  have hm : 1 < (m : ℚ) + 2 := by linarith [show 0 ≤ (m : ℚ) by positivity]
  have hn : 1 < (n : ℚ) + 2 := by linarith [show 0 ≤ (n : ℚ) by positivity]
  have he := congrArg latticeParameter h
  change latticeParameter (Quot.mk VietaJump (latticePoint ((m : ℚ) + 2))) =
    latticeParameter (Quot.mk VietaJump (latticePoint ((n : ℚ) + 2))) at he
  rw [latticeParameter_point _ hm, latticeParameter_point _ hn] at he
  exact_mod_cast (add_right_cancel he : (m : ℚ) = (n : ℚ))
