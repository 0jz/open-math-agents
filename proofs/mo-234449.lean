import OMAStatements.S_mo_234449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234449.main := by
  intro t ht0 ht1
  dsimp
  have h1 : 0 ≤ 1 - t := by linarith
  have h2 : 0 ≤ t := le_of_lt ht0
  have hsqt : Real.sqrt (t * t) = t := Real.sqrt_mul_self h2
  have hsqt2 : Real.sqrt (t / t) = 1 := by
    rw [div_self (ne_of_gt ht0), Real.sqrt_one]
  have hs11 : Real.sqrt ((1 - t) * (1 - t)) = 1 - t := Real.sqrt_mul_self h1
  have hs1 : Real.sqrt ((1 - t) * t) = Real.sqrt ((1-t) / t) * t := by
    have hp : 0 ≤ Real.sqrt ((1-t) / t) * t := by positivity
    have hl : 0 ≤ Real.sqrt ((1-t) * t) := Real.sqrt_nonneg _
    have e1 : (Real.sqrt ((1-t) * t)) ^ 2 = (1-t)*t := by
      rw [Real.sq_sqrt]
      positivity
    have e2 : (Real.sqrt ((1-t) / t) * t) ^ 2 = (1-t)*t := by
      rw [mul_pow, Real.sq_sqrt]
      · field_simp
      · positivity
    nlinarith
  have hsqv1 : Real.sqrt ((1 / (2 * t)) ^ 2) = 1 / (2*t) := by
    rw [Real.sqrt_sq]
    positivity
  have hsqv2 : Real.sqrt ((Real.sqrt ((1-t)/t))^2) = Real.sqrt ((1-t)/t) := by
    apply Real.sqrt_sq
    positivity
  have hsqv3 : Real.sqrt ((2 * (1-t))^2) = 2*(1-t) := by
    apply Real.sqrt_sq
    positivity
  have hd1 : 1 + Real.sqrt (t/t) * Real.sqrt ((1/(2*t))^2) ≠ 0 := by
    rw [hsqt2, hsqv1]
    positivity
  have hd2 : 1 + Real.sqrt ((1-t)/t) * Real.sqrt ((Real.sqrt ((1-t)/t))^2) ≠ 0 := by
    rw [hsqv2]
    have : 0 ≤ Real.sqrt ((1-t)/t) := Real.sqrt_nonneg _
    nlinarith
  have hd3 : 1 + Real.sqrt ((1-t)/(1-t)) * Real.sqrt ((2*(1-t))^2) ≠ 0 := by
    have hd : 1-t ≠ 0 := by linarith
    rw [div_self hd, Real.sqrt_one, hsqv3]
    positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hsqt, hsqv1, hsqt2]
    field_simp
    ring
  · apply (eq_div_iff hd2).2
    rw [hs1, hsqv2]
    have H := (eq_div_iff (ne_of_gt ht0)).1 (Real.sq_sqrt (show 0 ≤ (1-t)/t by positivity))
    nlinarith
  · rw [hs11, hsqv3]
    have hd : 1-t ≠ 0 := by linarith
    rw [div_self hd, Real.sqrt_one]
    field_simp
    ring
