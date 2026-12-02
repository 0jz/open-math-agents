import OMAStatements.S_mse_3626667

theorem OMA.solution : type_of% @OMA.S_mse_3626667.main := by
  intro q k n i hq hqn hprod hdiv hk
  subst hk
  have hsig : ArithmeticFunction.sigma 1 (q ^ 1) = q + 1 := by
    rw [pow_one, ArithmeticFunction.sigma_one_apply, hq.divisors]
    simp [Finset.sum_pair hq.ne_one.symm, add_comm]
  rw [hsig] at hprod hdiv
  have hi : i ≤ q + 1 := Nat.le_of_dvd (Nat.succ_pos q) hdiv
  have hle : i * (q + 1) ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
  nlinarith
