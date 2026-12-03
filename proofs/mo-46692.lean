import OMAStatements.S_mo_46692
import Mathlib

private lemma coord (a z : ℝ) : deriv (fun t : ℝ => (t^2 + a^2)/2) z = z := by
  have h := ((((hasDerivAt_id z).pow 2).add_const (a^2)).div_const 2).deriv
  simpa [id, mul_div_cancel_left₀] using h

private lemma coord' (a z : ℝ) : deriv (fun t : ℝ => (a^2 + t^2)/2) z = z := by
  simpa only [add_comm] using coord a z

theorem OMA.solution : type_of% @OMA.S_mo_46692.main := by
  intro x y
  simp only [coord, coord', deriv_id'']
  trivial
