import OMAStatements.S_mo_232888
import Mathlib

private lemma affineDer (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
  have h := (hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id (0 : ℝ)).mul_const b)
  change HasDerivAt (fun t : ℝ => a + t * b) (0 + 1 * b) 0 at h
  simpa only [zero_add, one_mul] using h

theorem OMA.solution : type_of% @OMA.S_mo_232888.main := by
  intro u v x hu hv
  have hi (t : ℝ) : deriv (fun y => u y + t * v y) x = deriv u x + t * deriv v x := by
    exact (hu.hasDerivAt.add (hv.hasDerivAt.const_mul t)).deriv
  simp_rw [hi]
  have h := (affineDer (u x) (v x)).mul (affineDer (deriv u x) (deriv v x))
  convert h.deriv using 1 <;> simp [add_comm, mul_comm]
