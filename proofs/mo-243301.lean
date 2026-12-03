import OMAStatements.S_mo_243301

theorem OMA.solution : type_of% @OMA.S_mo_243301.main := by
  intro lambda u₀
  refine ⟨?_, ?_, ?_⟩
  · simp
  · intro t
    let c : ℂ := Complex.I * lambda
    change HasDerivAt (fun s : ℝ => Complex.exp (c * s) * u₀)
      (c * (Complex.exp (c * t) * u₀)) t
    have h := (Complex.hasDerivAt_exp (c * (t : ℂ))).comp (t : ℂ)
      (hasDerivAt_const_mul c)
    rw [mul_comm (Complex.exp (c * (t : ℂ))) c] at h
    simpa only [Function.comp_apply, mul_assoc] using (h.mul_const u₀).comp_ofReal
  · intro t
    rw [norm_mul, mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
