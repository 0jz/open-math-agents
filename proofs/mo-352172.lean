import OMAStatements.S_mo_352172

namespace OMA.P_mo_352172

theorem solution : type_of% @OMA.S_mo_352172.main := by
  intro t x
  refine ⟨?_, ?_, ?_, by ring⟩
  · have h : HasDerivAt (fun z : ℝ => x ^ 3 - 3 * z * x) (-(3 * 1 * x)) t := by
      have h1 : HasDerivAt (fun z : ℝ => 3 * z * x) (3 * 1 * x) t :=
        ((hasDerivAt_id t).const_mul (3 : ℝ)).mul_const x
      exact h1.const_sub (x ^ 3)
    rwa [show -(3 * 1 * x) = -3 * x by ring] at h
  · have h1 : HasDerivAt (fun z : ℝ => z ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have h2 : HasDerivAt (fun z : ℝ => 3 * t * z) (3 * t) x := by
      simpa using (hasDerivAt_id x).const_mul (3 * t)
    exact h1.fun_sub h2
  · have h1 : HasDerivAt (fun z : ℝ => 3 * z ^ 2) (3 * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (3 : ℝ)
    have h2 := h1.sub_const (3 * t)
    rwa [show 3 * (2 * x) = 6 * x by ring] at h2

end OMA.P_mo_352172

theorem OMA.solution : type_of% @OMA.S_mo_352172.main :=
  OMA.P_mo_352172.solution
