import OMAStatements.S_mo_409365
import Mathlib

lemma OMA.w260_tele (θ : ℝ) (n : ℕ) :
    2 * Real.sin θ * (∑ j ∈ Finset.range n, Real.cos ((2 * j + 1) * θ)) = Real.sin (2 * n * θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : Real.sin (2 * ((n + 1 : ℕ) : ℝ) * θ) = Real.sin ((2 * n + 1) * θ + θ) := by
      push_cast; ring_nf
    have h2 : Real.sin (2 * (n : ℝ) * θ) = Real.sin ((2 * n + 1) * θ - θ) := by ring_nf
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring

theorem OMA.solution : type_of% @OMA.S_mo_409365.main := by
  have hθ : 0 < Real.sin (Real.pi / 21) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  have hφ : 0 < Real.sin (Real.pi / 7) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  have e1 := OMA.w260_tele (Real.pi / 21) 10
  have e2 := OMA.w260_tele (Real.pi / 7) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at e1 e2
  push_cast at e1 e2
  have s1 : Real.sin (2 * 10 * (Real.pi / 21)) = Real.sin (Real.pi / 21) := by
    rw [← Real.sin_pi_sub]; ring_nf
  have s2 : Real.sin (2 * 3 * (Real.pi / 7)) = Real.sin (Real.pi / 7) := by
    rw [← Real.sin_pi_sub]; ring_nf
  rw [s1] at e1
  rw [s2] at e2
  have c7 : Real.cos ((2 * 3 + 1) * (Real.pi / 21)) = 1 / 2 := by
    rw [show (2 * 3 + 1) * (Real.pi / 21) = Real.pi / 3 by ring]; exact Real.cos_pi_div_three
  have a1 : Real.cos ((2 * 0 + 1) * (Real.pi / 7)) = Real.cos ((2 * 1 + 1) * (Real.pi / 21)) := by
    ring_nf
  have a2 : Real.cos ((2 * 1 + 1) * (Real.pi / 7)) = Real.cos ((2 * 4 + 1) * (Real.pi / 21)) := by
    ring_nf
  have a3 : Real.cos ((2 * 2 + 1) * (Real.pi / 7)) = Real.cos ((2 * 7 + 1) * (Real.pi / 21)) := by
    ring_nf
  rw [a1, a2, a3] at e2
  have b1 : Real.cos (Real.pi / 21) = Real.cos ((2 * 0 + 1) * (Real.pi / 21)) := by ring_nf
  have b5 : Real.cos (5 * Real.pi / 21) = Real.cos ((2 * 2 + 1) * (Real.pi / 21)) := by ring_nf
  have b11 : Real.cos (11 * Real.pi / 21) = Real.cos ((2 * 5 + 1) * (Real.pi / 21)) := by ring_nf
  have b13 : Real.cos (13 * Real.pi / 21) = Real.cos ((2 * 6 + 1) * (Real.pi / 21)) := by ring_nf
  have b17 : Real.cos (17 * Real.pi / 21) = Real.cos ((2 * 8 + 1) * (Real.pi / 21)) := by ring_nf
  have b19 : Real.cos (19 * Real.pi / 21) = Real.cos ((2 * 9 + 1) * (Real.pi / 21)) := by ring_nf
  rw [b1, b5, b11, b13, b17, b19]
  have k1 : Real.cos ((2 * 1 + 1) * (Real.pi / 21)) + Real.cos ((2 * 4 + 1) * (Real.pi / 21))
      + Real.cos ((2 * 7 + 1) * (Real.pi / 21)) = 1 / 2 := by
    apply mul_left_cancel₀ (show 2 * Real.sin (Real.pi / 7) ≠ 0 by positivity)
    linear_combination e2
  have k2 : Real.cos ((2 * 0 + 1) * (Real.pi / 21)) + Real.cos ((2 * 1 + 1) * (Real.pi / 21))
      + Real.cos ((2 * 2 + 1) * (Real.pi / 21)) + Real.cos ((2 * 3 + 1) * (Real.pi / 21))
      + Real.cos ((2 * 4 + 1) * (Real.pi / 21)) + Real.cos ((2 * 5 + 1) * (Real.pi / 21))
      + Real.cos ((2 * 6 + 1) * (Real.pi / 21)) + Real.cos ((2 * 7 + 1) * (Real.pi / 21))
      + Real.cos ((2 * 8 + 1) * (Real.pi / 21)) + Real.cos ((2 * 9 + 1) * (Real.pi / 21))
      = 1 / 2 := by
    apply mul_left_cancel₀ (show 2 * Real.sin (Real.pi / 21) ≠ 0 by positivity)
    linear_combination e1
  linear_combination k2 - k1 - c7
