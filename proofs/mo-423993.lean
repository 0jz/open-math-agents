import OMAStatements.S_mo_423993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_423993.main := by
  intro r R a b hr hR
  have hlog : Real.log R - Real.log r ≠ 0 := by
    have := Real.log_lt_log hr hR
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro z hz _
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz; linarith
    have h1 : InnerProductSpace.HarmonicAt (fun w : ℂ => Real.log ‖id w‖) z :=
      analyticAt_id.harmonicAt_log_norm hz0
    have h2 := (InnerProductSpace.harmonicAt_const
      (a - ((b - a) / (Real.log R - Real.log r)) * Real.log r) (x := z)).add
      (h1.const_smul (c := (b - a) / (Real.log R - Real.log r)))
    convert h2 using 1
    funext w
    simp only [OMA.S_mo_423993.solution, Pi.add_apply, Pi.smul_apply, smul_eq_mul, id]
    ring
  · intro z hz
    simp [OMA.S_mo_423993.solution, hz]
  · intro z hz
    simp only [OMA.S_mo_423993.solution, hz]
    field_simp
    ring

