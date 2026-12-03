import OMAStatements.S_mo_238520
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_238520.main := by
  intro R k φ x hφ
  have hs : HasDerivAt (fun t : ℝ => 6 * deriv φ t)
      (6 * deriv (deriv φ) x) x := hφ.hasDerivAt.const_mul 6
  have hinner : (fun t => deriv (fun v => OMA.S_mo_238520.L R k (φ t) v) (deriv φ t)) =
      (fun t => 6 * deriv φ t) := by
    funext t
    simp [OMA.S_mo_238520.L]
    ring
  rw [hinner, hs.deriv]
  have hd := (((hasDerivAt_id (φ x)).pow 2).const_mul (R/2) |>.const_add (3 * deriv φ x ^ 2)).sub (((hasDerivAt_id (φ x)).pow 4).const_mul (k/4))
  change -(6 * _) + deriv _ _ = _
  rw [show deriv (fun u => OMA.S_mo_238520.L R k u (deriv φ x)) (φ x) = _ from hd.deriv]
  simp only [id_eq]
  ring
