import OMAStatements.S_mo_172825

open Set Filter

lemma mo172825_slope {f d : ℝ → ℝ} {R k x y : ℝ}
    (hd : ∀ z > R, HasDerivAt f (d z) z) (hk : ∀ z > R, k ≤ d z)
    (hx : R < x) (hxy : x ≤ y) : k * (y - x) ≤ f y - f x := by
  have hD (z : ℝ) (hz : R < z) :
      HasDerivAt (fun t => f t - k * t) (d z - k) z := by
    simpa only [id_eq, mul_one] using (hd z hz).fun_sub ((hasDerivAt_id z).const_mul k)
  have hm : MonotoneOn (fun t => f t - k * t) (Ioi R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
    · exact fun z hz => (hD z hz).continuousAt.continuousWithinAt
    · rw [isOpen_Ioi.interior_eq]
      exact fun z hz => (hD z hz).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioi.interior_eq]
      intro z hz
      rw [(hD z hz).deriv]
      exact sub_nonneg.mpr (hk z hz)
  have hh := hm hx (hx.trans_le hxy) hxy
  dsimp at hh
  linarith

lemma mo172825_affine {f : ℝ → ℝ} {T L : ℝ}
    (grow : ∀ r > T, r ^ 2 - L ≤ f r) (B D : ℝ) :
    ∃ S ≥ T, ∀ r > S, B * r + D < f r := by
  refine ⟨max T (max 0 (max (B + 1) (D + L))), le_max_left .., ?_⟩
  intro r hr
  have h1 := (lt_of_le_of_lt (le_max_right T _) hr)
  have h0 : 0 ≤ r := ((le_max_left (0 : ℝ) _).trans h1.le)
  have h2 := (lt_of_le_of_lt (le_max_right (0 : ℝ) _) h1)
  have h3 : B + 1 ≤ r := (le_max_left (B + 1) (D + L)).trans h2.le
  have h4 : D + L < r := (le_max_right (B + 1) (D + L)).trans_lt h2
  have h5 := mul_le_mul_of_nonneg_right h3 h0
  have h6 := grow r ((le_max_left T _).trans_lt hr)
  linarith [show r * r = r ^ 2 by ring]

lemma mo172825_core {f g p q P Q : ℝ → ℝ} {T C L : ℝ}
    (hf : ∀ r > T, HasDerivAt f (p r) r)
    (hg : ∀ r > T, HasDerivAt g (q r) r)
    (hp : ∀ r > T, HasDerivAt p (P r) r)
    (hq : ∀ r > T, HasDerivAt q (Q r) r)
    (hP : ∀ r > T, p r * q r - C ≤ P r)
    (hQ : ∀ r > T, p r ^ 2 - C ≤ Q r)
    (grow : ∀ r > T, r ^ 2 - L ≤ f r) : False := by
  let A := 2 * |C| + 1
  have hA : 1 ≤ A := by dsimp [A]; linarith [abs_nonneg C]
  have hAC : 2 * C ≤ A := by dsimp [A]; linarith [le_abs_self C]
  let b := T + 1
  have hb : T < b := by dsimp [b]; linarith
  have hqf (r : ℝ) (hr : T < r) :
      HasDerivAt (fun t => q t - f t) (Q r - p r) r := (hq r hr).fun_sub (hf r hr)
  have hqf' (r : ℝ) (hr : T < r) : -(C + 1) ≤ Q r - p r := by
    nlinarith [hQ r hr, sq_nonneg (p r - 1)]
  obtain ⟨S, hS, hfa⟩ := mo172825_affine grow (C + 1) (A - q b + f b - (C + 1) * b)
  let U := max S b
  have hTU : T ≤ U := hS.trans (le_max_left ..)
  have hqa (r : ℝ) (hr : U < r) : A ≤ q r := by
    have h1 := mo172825_slope hqf hqf' hb ((le_max_right S b).trans hr.le)
    have h2 := hfa r ((le_max_left S b).trans_lt hr)
    linarith
  obtain ⟨x, hx, hpx⟩ : ∃ x > U, A ≤ p x := by
    by_contra! hh
    let c := U + 1
    have hc : U < c := by dsimp [c]; linarith
    have hnf (r : ℝ) (hr : U < r) : HasDerivAt (fun t => -f t) (-p r) r :=
      (hf r (hTU.trans_lt hr)).fun_neg
    obtain ⟨V, _, hv⟩ := mo172825_affine grow A (f c - A * c)
    let r := max V c + 1
    have hVr : V < r := (le_max_left V c).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    have hcr : c ≤ r := (le_max_right V c).trans (le_add_of_nonneg_right zero_le_one)
    have h1 := mo172825_slope hnf (fun z hz => neg_le_neg (hh z hz).le) hc hcr
    linarith [hv r hVr]
  have hG (r : ℝ) (hr : U < r) :
      HasDerivAt (fun t => Real.exp (-g t) * (p t - A))
        (Real.exp (-g r) * (P r - q r * (p r - A))) r := by
    have hm := ((hg r (hTU.trans_lt hr)).fun_neg.exp).fun_mul
      ((hp r (hTU.trans_lt hr)).sub_const A)
    convert hm using 1 <;> first | rfl | ring
  have hG' (r : ℝ) (hr : U < r) :
      0 ≤ Real.exp (-g r) * (P r - q r * (p r - A)) := by
    apply mul_nonneg (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left (hqa r hr) (show 0 ≤ A by linarith)
    have h2 := mul_le_mul_of_nonneg_right hA (show 0 ≤ A by linarith)
    nlinarith [hP r (hTU.trans_lt hr)]
  have hpa (r : ℝ) (hr : x < r) : A ≤ p r := by
    have h1 := mo172825_slope hG hG' hx hr.le
    simp only [zero_mul] at h1
    have h2 := mul_nonneg (Real.exp_pos (-g x)).le (sub_nonneg.mpr hpx)
    have h3 : 0 ≤ Real.exp (-g r) * (p r - A) := by linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h3 (Real.exp_pos _))
  have hposp (r : ℝ) (hr : x < r) : 0 < p r := by linarith [hpa r hr]
  have hposq (r : ℝ) (hr : x < r) : 0 < q r := by linarith [hqa r (hx.trans hr)]
  have hd (r : ℝ) (hr : x < r) :
      HasDerivAt (fun t => -(p t)⁻¹ - (q t)⁻¹) (P r / p r ^ 2 + Q r / q r ^ 2) r := by
    have htr := hTU.trans_lt (hx.trans hr)
    have hd1 := (hp r htr).fun_inv (hposp r hr).ne'
    have hd2 := (hq r htr).fun_inv (hposq r hr).ne'
    simpa only [neg_div, neg_neg, sub_neg_eq_add] using hd1.fun_neg.fun_sub hd2
  have hd' (r : ℝ) (hr : x < r) : (1/2 : ℝ) ≤ P r / p r ^ 2 + Q r / q r ^ 2 := by
    have htr := hTU.trans_lt (hx.trans hr)
    have hpr : 1 ≤ p r := hA.trans (hpa r hr)
    have hqr : 1 ≤ q r := hA.trans (hqa r (hx.trans hr))
    have hpp := mul_le_mul_of_nonneg_right hpr (hposp r hr).le
    have hpq := mul_le_mul_of_nonneg_left hqr (hposp r hr).le
    have hp2 : 2 * C ≤ p r ^ 2 := by nlinarith [hAC.trans (hpa r hr)]
    have hqp : 2 * C ≤ p r * q r := by linarith [hAC.trans (hpa r hr)]
    have hPP : p r * q r ≤ 2 * P r := by linarith [hP r htr]
    have hQQ : p r ^ 2 ≤ 2 * Q r := by linarith [hQ r htr]
    have hPd : 0 < p r ^ 2 := pow_pos (hposp r hr) _
    have hQd : 0 < q r ^ 2 := pow_pos (hposq r hr) _
    have hPn : 0 ≤ P r / p r ^ 2 := div_nonneg (by nlinarith) hPd.le
    have hQn : 0 ≤ Q r / q r ^ 2 := div_nonneg (by linarith) hQd.le
    by_cases h : p r ≤ q r
    · have hm := mul_le_mul_of_nonneg_left h (hposp r hr).le
      have hh : (1/2 : ℝ) ≤ P r / p r ^ 2 := (le_div_iff₀ hPd).2 (by nlinarith)
      linarith
    · have hm := mul_le_mul_of_nonneg_right (le_of_not_ge h) (hposq r hr).le
      have hn := mul_le_mul_of_nonneg_left (le_of_not_ge h) (hposp r hr).le
      have hh : (1/2 : ℝ) ≤ Q r / q r ^ 2 := (le_div_iff₀ hQd).2 (by nlinarith)
      linarith
  let a := x + 1
  have ha : x < a := by dsimp [a]; linarith
  let z := a + 2 * (1 + (p a)⁻¹ + (q a)⁻¹)
  have haz : a ≤ z := by
    dsimp [z]
    linarith [inv_pos.mpr (hposp a ha), inv_pos.mpr (hposq a ha)]
  have hh := mo172825_slope hd hd' ha haz
  dsimp [z] at hh
  linarith [inv_pos.mpr (hposp z (ha.trans_le haz)), inv_pos.mpr (hposq z (ha.trans_le haz))]

lemma mo172825_d1 {v : ℝ → ℝ} {R r : ℝ} (h : ContDiffOn ℝ 2 v (Ioi R))
    (hr : R < r) : HasDerivAt v (deriv v r) r :=
  ((h.differentiableOn (by norm_num) r hr).differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt

lemma mo172825_d2 {v : ℝ → ℝ} {R r : ℝ} (h : ContDiffOn ℝ 2 v (Ioi R))
    (hr : R < r) : HasDerivAt (deriv v) (iteratedDeriv 2 v r) r := by
  have hd := h.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)
  have hh := ((hd.differentiableOn (by norm_num) r hr).differentiableAt
    (isOpen_Ioi.mem_nhds hr)).hasDerivAt
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact hh

lemma mo172825_growth {u : ℝ → ℝ} {R ε : ℝ} (hε : 0 < ε)
    (hne : ∀ r > R, u r ≠ 0)
    (ho : Asymptotics.IsBigO atTop u (fun r => Real.exp (-(Real.rpow r (2 + ε))))) :
    ∃ T ≥ R, ∃ L : ℝ, ∀ r > T, r ^ 2 - L ≤ -Real.log (u r) := by
  obtain ⟨K, hK, hbound⟩ := ho.exists_pos
  obtain ⟨B, hB⟩ := eventually_atTop.mp hbound.bound
  refine ⟨max R (max 1 B), le_max_left .., Real.log K, ?_⟩
  intro r hr
  have hrR := (le_max_left R _).trans_lt hr
  have hr' := (le_max_right R _).trans_lt hr
  have hr1 : 1 ≤ r := (le_max_left (1 : ℝ) B).trans hr'.le
  have hrB : B ≤ r := (le_max_right (1 : ℝ) B).trans hr'.le
  have hh := hB r hrB
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hh
  have hl := Real.log_le_log (abs_pos.mpr (hne r hrR)) hh
  rw [Real.log_mul hK.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_abs] at hl
  have hpow : r ^ (2 : ℕ) ≤ Real.rpow r (2 + ε) := by
    change r ^ (2 : ℕ) ≤ r ^ (2 + ε)
    simpa only [Real.rpow_two] using
      (Real.rpow_le_rpow_of_exponent_le hr1 (show (2 : ℝ) ≤ 2 + ε by linarith))
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_172825.main := by
  intro ε δ C hε hδ
  rintro ⟨R, u, w, hu, hw, hi, ho, hl⟩
  obtain ⟨T, hT, L, grow⟩ := mo172825_growth hε (fun r hr => (hi r hr).1) ho
  let f := fun r => -Real.log (u r)
  let g := fun r => w r + f r
  let p := fun r => -(deriv u r / u r)
  let q := fun r => deriv w r + p r
  let P := fun r => p r ^ 2 - iteratedDeriv 2 u r / u r
  let Q := fun r => iteratedDeriv 2 w r + P r
  have hf (r : ℝ) (hr : T < r) : HasDerivAt f (p r) r :=
    ((mo172825_d1 hu (hT.trans_lt hr)).log (hi r (hT.trans_lt hr)).1).fun_neg
  have hg (r : ℝ) (hr : T < r) : HasDerivAt g (q r) r :=
    (mo172825_d1 hw (hT.trans_lt hr)).fun_add (hf r hr)
  have hp (r : ℝ) (hr : T < r) : HasDerivAt p (P r) r := by
    have hne := (hi r (hT.trans_lt hr)).1
    have hh := ((mo172825_d2 hu (hT.trans_lt hr)).fun_div
      (mo172825_d1 hu (hT.trans_lt hr)) hne).fun_neg
    rw [show P r = -((iteratedDeriv 2 u r * u r - deriv u r * deriv u r) / u r ^ 2) by
      dsimp [P, p]
      field_simp [hne] <;> ring]
    exact hh
  have hq (r : ℝ) (hr : T < r) : HasDerivAt q (Q r) r :=
    (mo172825_d2 hw (hT.trans_lt hr)).fun_add (hp r hr)
  have hP (r : ℝ) (hr : T < r) : p r * q r - C ≤ P r := by
    dsimp [p, q, P]
    linarith [(hi r (hT.trans_lt hr)).2.2]
  have hQ (r : ℝ) (hr : T < r) : p r ^ 2 - C ≤ Q r := by
    dsimp [P, Q]
    linarith [(hi r (hT.trans_lt hr)).2.1]
  exact mo172825_core hf hg hp hq hP hQ grow
