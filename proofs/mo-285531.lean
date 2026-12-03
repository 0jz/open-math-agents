import OMAStatements.S_mo_285531

namespace OMA.P_mo_285531

open OMA.S_mo_285531

theorem solution :
    let u : ℝ → ℝ → ℝ := fun s x => s * x ^ 2
    (∫ s in (0:ℝ)..1, deriv (deriv (u s)) 0) ≠
      (∫ _s in (0:ℝ)..1, (1:ℝ)) * deriv (deriv (u 1)) 0 := by
  dsimp only
  have hd1 : ∀ s : ℝ, deriv (fun x : ℝ => s * x ^ 2) = fun x => 2 * s * x := by
    intro s
    ext x
    have h := ((hasDerivAt_pow 2 x).const_mul s).deriv
    convert h using 1
    ring
  have hd2 : ∀ s : ℝ, deriv (deriv (fun x : ℝ => s * x ^ 2)) 0 = 2 * s := by
    intro s
    rw [hd1 s]
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * s)).deriv
    simpa using h
  simp_rw [hd2]
  rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  norm_num

end OMA.P_mo_285531

theorem OMA.solution : type_of% @OMA.S_mo_285531.main := OMA.P_mo_285531.solution
