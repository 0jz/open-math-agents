import OMAStatements.S_mo_451503
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451503.main := by
  intro n hn c hc
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hsq : (c / Real.sqrt n) ^ 2 * n = c ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have h0 : 0 ≤ c / Real.sqrt n := div_nonneg hc hs.le
  refine ⟨fun x hx => ?_, fun _ => c / Real.sqrt n, fun _ => rfl, ?_⟩
  · calc c ^ 2 = ∑ _i : Fin n, (c / Real.sqrt n) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ]; linarith [hsq]
      _ ≤ ∑ i, (x i) ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ h0 (hx i) 2
  · simp [Finset.sum_const, Finset.card_univ]; linarith [hsq]
