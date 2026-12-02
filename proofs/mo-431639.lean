import OMAStatements.S_mo_431639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431639.main := by
  intro a b lam x
  have hd1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a * Real.exp (lam*t) + b * Real.exp (-lam*t))
      (a * (Real.exp (lam*t) * lam) + b * (Real.exp (-lam*t) * (-lam))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => lam * t) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    have h2 : HasDerivAt (fun t : ℝ => -lam * t) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    exact (h1.exp.const_mul a).add (h2.exp.const_mul b)
  have e1 : deriv (fun t : ℝ => a * Real.exp (lam*t) + b * Real.exp (-lam*t)) =
      fun t => a * (Real.exp (lam*t) * lam) + b * (Real.exp (-lam*t) * (-lam)) :=
    funext fun t => (hd1 t).deriv
  have hd2 : HasDerivAt (fun t : ℝ => a * (Real.exp (lam*t) * lam) + b * (Real.exp (-lam*t) * (-lam)))
      (a * ((Real.exp (lam*x) * lam) * lam) + b * ((Real.exp (-lam*x) * (-lam)) * (-lam))) x := by
    have h1 : HasDerivAt (fun t : ℝ => lam * t) lam x := by
      simpa using (hasDerivAt_id x).const_mul lam
    have h2 : HasDerivAt (fun t : ℝ => -lam * t) (-lam) x := by
      simpa using (hasDerivAt_id x).const_mul (-lam)
    exact ((h1.exp.mul_const lam).const_mul a).add ((h2.exp.mul_const (-lam)).const_mul b)
  rw [e1, hd2.deriv]
  ring
