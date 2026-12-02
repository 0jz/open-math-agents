import OMAStatements.S_mo_140407

open MeasureTheory OMA.S_mo_140407

lemma oma140407_gauss {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (b * |x| + c - a * x ^ 2)) := by
  have he (x : ℝ) : b * |x| - a / 2 * x ^ 2 ≤ b ^ 2 / (2 * a) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * a)).2
    have habs := congrArg (fun t : ℝ => a ^ 2 * t) (sq_abs x)
    nlinarith [sq_nonneg (a * |x| - b)]
  have H := (integrable_exp_neg_mul_sq (show 0 < a / 2 by positivity)).const_mul
    (Real.exp (c + b ^ 2 / (2 * a)))
  refine H.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  change ‖Real.exp (b * |x| + c - a * x ^ 2)‖ ≤
    Real.exp (c + b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * x ^ 2)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [he x])

lemma oma140407_bdd (lam eta hstar : ℝ) (L : NNReal) (hlam : 0 < lam) (heta : 0 < eta) :
    BddAbove (admissibleRatios lam eta hstar L) := by
  let a := lam / 2
  let q := fun x : ℝ => (L : ℝ) * |x| + (L : ℝ) * |hstar|
  let E := fun (t x : ℝ) => Real.exp (t * q x - a * x ^ 2)
  have hE (t : ℝ) : Integrable (E t) := by
    simpa only [E, q, mul_add, ← mul_assoc] using
      (oma140407_gauss (a := a) (by dsimp [a]; positivity)
        (t * (L : ℝ)) (t * ((L : ℝ) * |hstar|)))
  have hd : 0 < ∫ x, E (-eta) x := integral_exp_pos (hE (-eta))
  have hA : 0 ≤ ∫ x, E (eta + 1) x := integral_nonneg fun x => (Real.exp_pos _).le
  refine ⟨(∫ x, E (eta + 1) x) / (∫ x, E (-eta) x), ?_⟩
  rintro r ⟨u, h0, hL, rfl⟩
  have hu (x : ℝ) : |u x| ≤ q x := by
    have hh : |x - hstar| ≤ |x| + |hstar| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le x 0 hstar
    have hx := hL.dist_le_mul x hstar
    rw [h0, Real.dist_eq, Real.dist_eq, sub_zero] at hx
    exact hx.trans (by
      change (L : ℝ) * |x - hstar| ≤ (L : ℝ) * |x| + (L : ℝ) * |hstar|
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hh L.coe_nonneg)
  have huc := hL.continuous
  let D := fun x : ℝ => Real.exp (-(eta * u x)) * Real.exp (-(a * x ^ 2))
  let N := fun x : ℝ => u x * Real.exp (-(eta * u x)) * Real.exp (-(a * x ^ 2))
  have hneg (x : ℝ) : -(eta * u x) ≤ eta * q x := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hu x)) heta.le
  have hDupper (x : ℝ) : ‖D x‖ ≤ E eta x := by
    simp only [D, E, ← Real.exp_add, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    linarith [hneg x]
  have hDlower (x : ℝ) : E (-eta) x ≤ D x := by
    simp only [E, D, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hu x)) heta.le
    linarith
  have hNupper (x : ℝ) : ‖N x‖ ≤ E (eta + 1) x := by
    simp only [N, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (q x) * Real.exp (eta * q x) * Real.exp (-(a * x ^ 2)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul ((hu x).trans (by linarith [Real.add_one_le_exp (q x)]))
          (Real.exp_le_exp.mpr (hneg x)) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = E (eta + 1) x := by
        simp only [E, ← Real.exp_add]
        congr 1
        ring
  have hDi : Integrable D := (hE eta).mono' (by dsimp [D]; fun_prop)
    (Filter.Eventually.of_forall hDupper)
  have hNi : Integrable N := (hE (eta + 1)).mono' (by dsimp [N]; fun_prop)
    (Filter.Eventually.of_forall hNupper)
  have hdl := integral_mono (hE (-eta)) hDi hDlower
  have hn := integral_mono hNi (hE (eta + 1)) (fun x =>
    (show N x ≤ ‖N x‖ by rw [Real.norm_eq_abs]; exact le_abs_self _).trans (hNupper x))
  change (∫ x, N x) / (∫ x, D x) ≤ _
  exact (div_le_div_of_nonneg_right hn (hd.trans_le hdl).le).trans
    (div_le_div_of_nonneg_left hA hd hdl)

theorem OMA.solution : type_of% @OMA.S_mo_140407.main := by
  intro lam eta hstar L hlam heta
  change IsLUB (admissibleRatios lam eta hstar L) (sSup (admissibleRatios lam eta hstar L))
  apply isLUB_csSup
  · refine ⟨delta lam eta (fun _ => 0), fun _ => 0, rfl, ?_, rfl⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_self]
    positivity
  · exact oma140407_bdd lam eta hstar L hlam heta
