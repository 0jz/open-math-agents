import OMAStatements.S_mo_145702

theorem OMA.solution : type_of% @OMA.S_mo_145702.main := by
  intro α β w y z x hy hz hx t
  have hsum (s : ℝ) : HasDerivAt (fun u => y u + z u + x u) 0 s := by
    have hzero : (-(1 - α) * y s * w s - α * y s * z s) +
        ((1 - α) * y s * w s + (α * y s - β) * z s) + β * z s = 0 := by
      ring
    have h := ((hy s).fun_add (hz s)).fun_add (hx s)
    rw [hzero] at h
    exact h
  exact is_const_of_deriv_eq_zero (fun s => (hsum s).differentiableAt)
    (fun s => (hsum s).deriv) t 0
