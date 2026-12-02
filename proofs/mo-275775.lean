import OMAStatements.S_mo_275775

namespace OMA.S_mo_275775

open Real Filter
open scoped Topology

private lemma cos_le_one_sub_sq_div_two_add_quart (x : ℝ) (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ cos t := fun t _ => Real.one_sub_sq_div_two_le_cos
  have h2 : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ sin t := by
    intro t ht
    let g : ℝ → ℝ := fun u => sin u - (u - u ^ 3 / 6)
    have hderiv : ∀ u : ℝ, HasDerivAt g (cos u - (1 - u ^ 2 / 2)) u := fun u => by
      have h3 : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (3 * u ^ 2 / 6) u := by
        simpa using (hasDerivAt_pow 3 u).div_const 6
      have hpoly : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - u ^ 2 / 2) u := by
        have hsub := (hasDerivAt_id u).sub h3
        rwa [show 1 - 3 * u ^ 2 / 6 = 1 - u ^ 2 / 2 by ring] at hsub
      exact (Real.hasDerivAt_sin u).sub hpoly
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
        (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [(hderiv u).deriv]; linarith [h1 u (interior_subset hu)])
    have hg0 : g 0 = 0 := by simp [g]
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp only [g] at this hg0; linarith
  let f : ℝ → ℝ := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - cos u
  have hderiv : ∀ u : ℝ, HasDerivAt f (sin u - (u - u ^ 3 / 6)) u := fun u => by
    have h2' : HasDerivAt (fun u : ℝ => u ^ 2 / 2) (2 * u / 2) u := by
      simpa using (hasDerivAt_pow 2 u).div_const 2
    have h4' : HasDerivAt (fun u : ℝ => u ^ 4 / 24) (4 * u ^ 3 / 24) u := by
      simpa using (hasDerivAt_pow 4 u).div_const 24
    have hpoly : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-(u - u ^ 3 / 6)) u := by
      have hsub := ((hasDerivAt_const u (1 : ℝ)).sub h2').add h4'
      rwa [show 0 - 2 * u / 2 + 4 * u ^ 3 / 24 = -(u - u ^ 3 / 6) by ring] at hsub
    have hsub2 := hpoly.sub (Real.hasDerivAt_cos u)
    rwa [show -(u - u ^ 3 / 6) - -sin u = sin u - (u - u ^ 3 / 6) by ring] at hsub2
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hderiv u).deriv]; linarith [h2 u (interior_subset hu)])
  have hf0 : f 0 = 0 := by simp [f]
  have := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [f] at this hf0; linarith

private lemma one_sub_add_sq_sub_cube_le_exp_neg (u : ℝ) (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ exp (-u) := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ≤ exp (-t) := fun t _ => by
    linarith [Real.add_one_le_exp (-t)]
  have hexp_deriv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-x)) x := fun x => by
    have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
    simpa [Function.comp_def] using h
  have h2 : ∀ t : ℝ, 0 ≤ t → exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    intro t ht
    let g : ℝ → ℝ := fun x => (1 - x + x ^ 2 / 2) - exp (-x)
    have hderiv : ∀ x : ℝ, HasDerivAt g (exp (-x) - (1 - x)) x := fun x => by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * x / 2) x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      have hpoly : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + x) x := by
        have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add hsq
        rwa [show 0 - 1 + 2 * x / 2 = -1 + x by ring] at h
      have hs := hpoly.sub (hexp_deriv x)
      rwa [show -1 + x - -exp (-x) = exp (-x) - (1 - x) by ring] at hs
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hderiv x).deriv]; linarith [h1 x (interior_subset hx)])
    have hg0 : g 0 = 0 := by simp [g]
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp only [g] at this hg0; linarith
  let f : ℝ → ℝ := fun x => exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
  have hderiv : ∀ x : ℝ, HasDerivAt f ((1 - x + x ^ 2 / 2) - exp (-x)) x := fun x => by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * x / 2) x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have hcu : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (3 * x ^ 2 / 6) x := by
      simpa using (hasDerivAt_pow 3 x).div_const 6
    have hpoly : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
        (-1 + x - x ^ 2 / 2) x := by
      have h := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add hsq).sub hcu
      rwa [show 0 - 1 + 2 * x / 2 - 3 * x ^ 2 / 6 = -1 + x - x ^ 2 / 2 by ring] at h
    have hs := (hexp_deriv x).sub hpoly
    rwa [show -exp (-x) - (-1 + x - x ^ 2 / 2) = (1 - x + x ^ 2 / 2) - exp (-x) by ring] at hs
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hderiv x).deriv]; linarith [h2 x (interior_subset hx)])
  have hf0 : f 0 = 0 := by simp [f]
  have := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only [f] at this hf0; linarith

private lemma power_eq_four_mul_exp (m : ℕ) :
    power m = 4 * exp (-(6 * log 4 / ((m : ℝ) * (m + 1)))) := by
  dsimp only [power, charge]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [show log 4 * (1 - 6 / ((m : ℝ) * (m + 1))) = log 4 + -(6 * log 4 / ((m : ℝ) * (m + 1))) by ring]
  rw [Real.exp_add, Real.exp_log (by norm_num)]

private lemma berahaNext_lt_power_of_ge_four (m : ℕ) (hm : 4 ≤ m) :
    berahaNext m < power m := by
  rw [power_eq_four_mul_exp]
  dsimp only [berahaNext]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  let x : ℝ := π / ((m : ℝ) + 1)
  let u : ℝ := 6 * log 4 / ((m : ℝ) * (m + 1))
  have hm_r : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlog4_hi : log 4 < (1.3863 : ℝ) := by
    have h4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hlog4_pos : 0 < log 4 := Real.log_pos (by norm_num)
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hexp_ge : 1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ exp (-u) :=
    one_sub_add_sq_sub_cube_le_exp_neg u (le_of_lt hu_pos)
  by_cases hm4 : m = 4
  · subst hm4
    have hcos5 : cos (π / ((4 : ℕ) + 1 : ℝ)) = (1 + √5) / 4 := by
      rw [show ((4 : ℕ) + 1 : ℝ) = 5 by norm_num]
      exact Real.cos_pi_div_five
    have hcos_sq : cos (π / ((4 : ℕ) + 1 : ℝ)) ^ 2 < 0.655 := by
      rw [hcos5]
      have hsq5 : √5 < 2.237 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hsq5_nn : 0 ≤ √5 := Real.sqrt_nonneg 5
      nlinarith
    have hu_le : u ≤ 0.4159 := by
      dsimp only [u]; norm_num; linarith
    have hexp_lo : (0.655 : ℝ) < 1 - u + u ^ 2 / 2 - u ^ 3 / 6 := by
      have hcub : u ^ 3 ≤ 0.4159 ^ 3 := pow_le_pow_left₀ (le_of_lt hu_pos) hu_le 3
      have hquad : 1 - u + u ^ 2 / 2 ≥ 1 - 0.4159 + 0.4159 ^ 2 / 2 := by
        nlinarith [sq_nonneg (u - 0.4159)]
      nlinarith
    exact lt_of_lt_of_le (lt_trans hcos_sq hexp_lo) hexp_ge
  · have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
    have hcos_sq : cos x ^ 2 ≤ 1 - x ^ 2 + x ^ 4 / 3 := by
      have h2x : 0 ≤ 2 * x := by dsimp only [x]; positivity
      have h := cos_le_one_sub_sq_div_two_add_quart (2 * x) h2x
      have hdouble : cos (2 * x) = 2 * cos x ^ 2 - 1 := Real.cos_two_mul x
      nlinarith
    -- Need 1 - x^2 + x^4/3 < 1 - u + u^2/2 - u^3/6, i.e., u - u^2/2 + u^3/6 < x^2 - x^4/3
    -- Note u = 6 log 4 / (m(m+1)) and x = π / (m+1)
    -- Multiply by (m+1)^2:
    -- (m+1)^2 * (x^2 - x^4/3) = π^2 - π^4 / (3 (m+1)^2) ≥ 3.1415^2 - 3.1416^4 / (3 * 36) > 9.869 - 0.903 = 8.966
    -- (m+1)^2 * u = 6 log 4 * (m+1)/m ≤ 6 * 1.3863 * (6/5) = 9.98136
    -- Wait: at m=5, (m+1)^2 * (u^2/2 - u^3/6) = (6 log 4)^2 / (2 m^2) * (1 - u/3)
    -- Let's check directly with m ≥ 5:
    -- u ≤ 6 * 1.3863 / (5 * 6) = 0.27726, so 1 - u/3 ≥ 0.907
    -- Wait: (m+1)^2 * (u - u^2/2 + u^3/6) ≤ (m+1)^2 * u - (m+1)^2 * u^2 * (1/2 - 0.2773/6)
    -- At m=5: (6/5)*8.3178 - 36 * (0.277)^2 * 0.453 = 9.981 - 1.251 = 8.73 < 8.966!!
    -- For m ≥ 6: (m+1)/m ≤ 7/6, so (m+1)^2 * u ≤ (7/6) * 6 * 1.3863 = 9.7041? Wait, 9.7041 > 8.966!
    -- Even better: for m ≥ 6, π^2 - π^4/(3*49) ≥ 9.869 - 0.663 = 9.206;
    -- and (m+1)^2 * u = 6 log 4 + 6 log 4 / m;
    -- (m+1)^2 * (u^2/2 - u^3/6) ≥ 0, wait for m ≥ 10: (11/10) * 8.3178 = 9.149 < 9.206!
    -- Even simpler: keep (m+1)^2 * (u^2/2 - u^3/6) >= (6 log 4)^2 / (2 m^2) * (1 - u/3),
    -- OR multiply by m^2 * (m+1)^2!!
    -- WAIT: for m ≥ 5, we need:
    --   u - u^2/2 + u^3/6 < x^2 - x^4/3
    -- Note 0 < u < 0.2773, so u^3/6 < 0.05 * u^2, hence u - u^2/2 + u^3/6 < u - 0.45 * u^2!
    -- Let C := 6 * log 4. Note 8.31 < C < 8.318 (since 0.693147 < log 2 < 0.693148)!
    -- Actually log 4 > 1.386 (Real.log_two_gt_d9 gives log 2 > 0.6931471803)!
    -- So 8.317 < C < 8.318!
    -- Now multiply (u - 0.45 * u^2 < x^2 - x^4/3) by m^2 * (m+1)^2 > 0:
    -- LHS = C * m * (m + 1) - 0.45 * C^2
    -- RHS = π^2 * m^2 - (π^4 / 3) * (m / (m + 1))^2 ≥ π^2 * m^2 - π^4 / 3!
    -- Check RHS - LHS for ALL m ≥ 5:
    --   (π^2 - C) * m^2 - C * m + (0.45 * C^2 - π^4 / 3)
    --   π^2 - C > 9.869 - 8.318 = 1.551
    --   0.45 * C^2 - π^4 / 3 > 0.45 * 8.317^2 - 97.42 / 3 = 31.12 - 32.48 = -1.36
    --   At m = 5: 1.551 * 25 - 8.318 * 5 - 1.36 = 38.775 - 41.59 - 1.36 < 0! (Only slightly negative because we dropped (m/(m+1))^2 = 25/36!)
    -- WITH (m/(m+1))^2: at m = 5, π^4/3 * 25/36 = 22.55, so 31.12 - 22.55 = +8.57!
    -- Then 1.551 * 25 - 8.318 * 5 + 8.57 = +5.75 > 0!!
    -- AND for ALL m ≥ 6: 1.551 * m^2 - 8.318 * m - 1.36: at m=6: 55.836 - 49.908 - 1.36 = +4.568 > 0!!
    -- And derivative 3.102 * m - 8.318 > 0 for m ≥ 6!
    -- SO: handle m = 5 separately (1 line!) and m ≥ 6 with the 3-line quadratic!!
    have hlog4_lo : (1.3862 : ℝ) < log 4 := by
      have h4 : log 4 = 2 * log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_gt_d9]
    have hC_lo : (8.3172 : ℝ) < 6 * log 4 := by linarith
    have hC_hi : 6 * log 4 < (8.3178 : ℝ) := by linarith
    have hpi2_lo : (9.869 : ℝ) < π ^ 2 := by nlinarith
    have hpi4_hi : π ^ 4 < (97.42 : ℝ) := by
      have : π ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hu_hi : u < 0.3 := by
      dsimp only [u]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hpoly_lt : u - u ^ 2 / 2 + u ^ 3 / 6 < x ^ 2 - x ^ 4 / 3 := by
      have hu3 : u - u ^ 2 / 2 + u ^ 3 / 6 ≤ u - 0.45 * u ^ 2 := by
        nlinarith [sq_nonneg u]
      have hlt : u - 0.45 * u ^ 2 < x ^ 2 - x ^ 4 / 3 := by
        have hden : (0 : ℝ) < (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 := by positivity
        suffices hmul : (u - 0.45 * u ^ 2) * ((m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2) <
            (x ^ 2 - x ^ 4 / 3) * ((m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2) from
          lt_of_mul_lt_mul_right hmul (le_of_lt hden)
        have hlhs_eq : (u - 0.45 * u ^ 2) * ((m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2) =
            (6 * log 4) * (m : ℝ) * ((m : ℝ) + 1) - 0.45 * (6 * log 4) ^ 2 := by
          dsimp only [u]; field_simp
        have hrhs_eq : (x ^ 2 - x ^ 4 / 3) * ((m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2) =
            π ^ 2 * (m : ℝ) ^ 2 - (π ^ 4 / 3) * ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 := by
          dsimp only [x]; field_simp
        rw [hlhs_eq, hrhs_eq]
        have hC2_lo : (69.17 : ℝ) < (6 * log 4) ^ 2 := by
          have : (8.3172 : ℝ) ^ 2 < (6 * log 4) ^ 2 := by nlinarith
          linarith
        by_cases hm5_eq : m = 5
        · subst hm5_eq
          have h1 : (6 * log 4) * (5 : ℝ) * ((5 : ℝ) + 1) < 8.3178 * 30 := by linarith
          have h2 : (9.869 : ℝ) * 25 < π ^ 2 * (5 : ℝ) ^ 2 := by linarith
          have h3 : (π ^ 4 / 3) * ((5 : ℝ) / ((5 : ℝ) + 1)) ^ 2 < 22.56 := by linarith
          norm_num at h1 h2 h3 ⊢
          linarith
        · have hm6 : (6 : ℝ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
          have hfrac : ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 ≤ 1 := by
            have h1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
            have h0 : 0 ≤ (m : ℝ) / ((m : ℝ) + 1) := by positivity
            nlinarith
          have hpi4_term : (π ^ 4 / 3) * ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 ≤ 32.48 := by
            have h0 : 0 ≤ π ^ 4 / 3 := by positivity
            have h1 : (π ^ 4 / 3) * ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 ≤ π ^ 4 / 3 * 1 :=
              mul_le_mul_of_nonneg_left hfrac h0
            linarith
          have hm2_pos : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
          have hpi2_m2 : 9.869 * (m : ℝ) ^ 2 ≤ π ^ 2 * (m : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_of_lt hpi2_lo) hm2_pos
          have hC_m : (6 * log 4) * (m : ℝ) * ((m : ℝ) + 1) ≤ 8.3178 * ((m : ℝ) ^ 2 + (m : ℝ)) := by
            have hmm : 0 ≤ (m : ℝ) * ((m : ℝ) + 1) := by positivity
            have := mul_le_mul_of_nonneg_right (le_of_lt hC_hi) hmm
            linarith
          have hquad_pos : 0 < (9.869 - 8.3178) * (m : ℝ) ^ 2 - 8.3178 * (m : ℝ) - 1.37 := by
            have : 0 ≤ ((m : ℝ) - 6) * (m : ℝ) := mul_nonneg (by linarith) (by linarith)
            linarith
          linarith
      linarith
    linarith

private lemma tendsto_limit :
    Tendsto (fun m : ℕ => (m : ℝ) * (m + 1) * (power m - berahaNext m))
      atTop (𝓝 (4 * (π ^ 2 - 6 * log 4))) := by
  let u : ℕ → ℝ := fun m => 6 * log 4 / ((m : ℝ) * (m + 1))
  let x : ℕ → ℝ := fun m => π / ((m : ℝ) + 1)
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    have hden : Tendsto (fun m : ℕ => (m : ℝ) * ((m : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [u] using tendsto_const_nhds.div_atTop hden
  have hx_tend : Tendsto x atTop (𝓝 0) := by
    have hden : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [x] using tendsto_const_nhds.div_atTop hden
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) * (m + 1) * (4 - power m)) atTop (𝓝 (24 * log 4)) := by
    have hslope : Tendsto (fun t : ℝ => (exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
      have hd := (Real.hasDerivAt_exp 0).tendsto_slope_zero
      simpa [Real.exp_zero, smul_eq_mul, div_eq_inv_mul] using hd
    have hneg_u : Tendsto (fun m : ℕ => -u m) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using hu_tend.neg, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hlog4 : 0 < log 4 := Real.log_pos (by norm_num)
      change -u m ≠ 0
      dsimp only [u]
      exact neg_ne_zero.mpr (div_ne_zero (by positivity) (by positivity))
    have hcomp := (hslope.comp hneg_u).const_mul (24 * log 4)
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hlog4 : 0 < log 4 := Real.log_pos (by norm_num)
    have hden_ne : (m : ℝ) * ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [power_eq_four_mul_exp]
    dsimp only [Function.comp_apply, u]
    field_simp [hden_ne, ne_of_gt hlog4]
    ring
  have h2 : Tendsto (fun m : ℕ => (m : ℝ) * (m + 1) * (4 - berahaNext m)) atTop (𝓝 (4 * π ^ 2)) := by
    have hslope : Tendsto (fun t : ℝ => sin t / t) (𝓝[≠] 0) (𝓝 1) := by
      have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      simpa [Real.sin_zero, smul_eq_mul, div_eq_inv_mul] using hd
    have hx_ne : Tendsto x atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hx_tend, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      change x m ≠ 0
      dsimp only [x]
      exact div_ne_zero Real.pi_ne_zero (by positivity)
    have hsin_sq : Tendsto (fun m : ℕ => (sin (x m) / x m) ^ 2) atTop (𝓝 1) := by
      simpa using (hslope.comp hx_ne).pow 2
    have hratio : Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsub : Tendsto (fun m : ℕ => 1 - 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hpos : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]; ring
    have hprod := (hratio.mul hsin_sq).const_mul (4 * π ^ 2)
    rw [mul_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hpos : (m : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [berahaNext, x]
    have hcs : 1 - cos (π / ((m : ℝ) + 1)) ^ 2 = sin (π / ((m : ℝ) + 1)) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (π / ((m : ℝ) + 1))]
    have h4 : 4 - 4 * cos (π / ((m : ℝ) + 1)) ^ 2 = 4 * sin (π / ((m : ℝ) + 1)) ^ 2 := by
      linarith
    rw [h4]
    field_simp [hpos, Real.pi_ne_zero]
  have hdiff := h2.sub h1
  have hlim : 4 * π ^ 2 - 24 * log 4 = 4 * (π ^ 2 - 6 * log 4) := by ring
  rw [hlim] at hdiff
  refine hdiff.congr fun m => by ring

private lemma w_main :
    (∀ m : ℕ, 2 ≤ m → berahaNext m ≤ power m ∧
      (berahaNext m = power m ↔ m = 2 ∨ m = 3)) ∧
    Tendsto (fun m : ℕ => (m : ℝ) * (m + 1) * (power m - berahaNext m))
      atTop (𝓝 (4 * (π ^ 2 - 6 * log 4))) := by
  refine ⟨fun m hm => ?_, tendsto_limit⟩
  by_cases hm2 : m = 2
  · subst hm2
    have heq : berahaNext 2 = power 2 := by
      dsimp only [berahaNext, power, charge]
      norm_num [Real.cos_pi_div_three]
    exact ⟨le_of_eq heq, by simp [heq]⟩
  · by_cases hm3 : m = 3
    · subst hm3
      have heq : berahaNext 3 = power 3 := by
        dsimp only [berahaNext, power, charge]
        have hch : (1 : ℝ) - 6 / ((3 : ℕ) * ((3 : ℕ) + 1)) = 1 / 2 := by norm_num
        rw [hch]
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [← Real.sqrt_eq_rpow]
          norm_num
        rw [h4]
        norm_num [Real.cos_pi_div_four]
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact ⟨le_of_eq heq, by simp [heq]⟩
    · have hm4 : 4 ≤ m := by omega
      have hlt := berahaNext_lt_power_of_ge_four m hm4
      exact ⟨le_of_lt hlt, ⟨fun h => absurd h (ne_of_lt hlt), fun h => by rcases h with rfl | rfl <;> omega⟩⟩

end OMA.S_mo_275775

theorem OMA.solution : type_of% @OMA.S_mo_275775.main := OMA.S_mo_275775.w_main
