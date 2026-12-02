import OMAStatements.S_mo_229254

open OMA.S_mo_229254 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_229254.main := by
  constructor
  · intro a1 a2 a3 a4 p q r h
    let f : ℂ[X] :=
      X ^ 5 - C (a1 + 5) * X ^ 4 + C (a2 + 10) * X ^ 3 - C (a3 + 10) * X ^ 2 + C (a4 + 5) * X - 1
    let g : ℂ[X] :=
      (X ^ 3 + C p * X ^ 2 + C q * X - 1) * (X ^ 2 + C r * X + 1)
    have hfg : f = g := by
      apply Polynomial.funext
      intro x
      simpa [f, g] using h x
    have hc4 : f.coeff 4 = g.coeff 4 := congrArg (fun P => P.coeff 4) hfg
    have hc3 : f.coeff 3 = g.coeff 3 := congrArg (fun P => P.coeff 3) hfg
    have hc2 : f.coeff 2 = g.coeff 2 := congrArg (fun P => P.coeff 2) hfg
    have hc1 : f.coeff 1 = g.coeff 1 := congrArg (fun P => P.coeff 1) hfg
    have g_exp : g = X ^ 5 + C (p + r) * X ^ 4 + C (p * r + q + 1) * X ^ 3 +
        C (p + q * r - 1) * X ^ 2 + C (q - r) * X - 1 := by
      dsimp only [g]; simp only [map_add, map_sub, map_mul, map_one]; ring
    rw [g_exp] at hc4 hc3 hc2 hc1
    simp only [f, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one] at hc4 hc3 hc2 hc1
    norm_num at hc4 hc3 hc2 hc1
    have ha1 : a1 = -p - r - 5 := by linear_combination -hc4
    have ha2 : a2 = p * r + q - 9 := by linear_combination hc3
    have ha3 : a3 = -p - q * r - 9 := by linear_combination -hc2
    have ha4 : a4 = q - r - 5 := by linear_combination hc1
    rw [ha1, ha2, ha3, ha4]
    unfold P5
    ring
  · intro a1 a2 a3 a4 a5 p q r s h
    let f : ℂ[X] :=
      X ^ 6 - C (a1 + 6) * X ^ 5 + C (a2 + 15) * X ^ 4 - C (a3 + 20) * X ^ 3 +
        C (a4 + 15) * X ^ 2 - C (a5 + 6) * X + 1
    let g : ℂ[X] :=
      (X ^ 3 + C p * X ^ 2 + C q * X - 1) * (X ^ 3 + C r * X ^ 2 + C s * X - 1)
    have hfg : f = g := by
      apply Polynomial.funext
      intro x
      simpa [f, g] using h x
    have hc5 : f.coeff 5 = g.coeff 5 := congrArg (fun P => P.coeff 5) hfg
    have hc4 : f.coeff 4 = g.coeff 4 := congrArg (fun P => P.coeff 4) hfg
    have hc3 : f.coeff 3 = g.coeff 3 := congrArg (fun P => P.coeff 3) hfg
    have hc2 : f.coeff 2 = g.coeff 2 := congrArg (fun P => P.coeff 2) hfg
    have hc1 : f.coeff 1 = g.coeff 1 := congrArg (fun P => P.coeff 1) hfg
    have g_exp : g = X ^ 6 + C (p + r) * X ^ 5 + C (p * r + q + s) * X ^ 4 +
        C (p * s + q * r - 2) * X ^ 3 + C (q * s - p - r) * X ^ 2 + C (-q - s) * X + 1 := by
      dsimp only [g]; simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]; ring
    rw [g_exp] at hc5 hc4 hc3 hc2 hc1
    simp only [f, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one] at hc5 hc4 hc3 hc2 hc1
    norm_num at hc5 hc4 hc3 hc2 hc1
    have ha1 : a1 = -p - r - 6 := by linear_combination -hc5
    have ha2 : a2 = p * r + q + s - 15 := by linear_combination hc4
    have ha3 : a3 = -p * s - q * r - 18 := by linear_combination -hc3
    have ha4 : a4 = q * s - p - r - 15 := by linear_combination hc2
    have ha5 : a5 = q + s - 6 := by linear_combination -hc1
    rw [ha1, ha2, ha3, ha4, ha5]
    unfold P6
    ring
