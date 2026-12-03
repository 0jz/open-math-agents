import OMAStatements.S_arxiv_2001_01615

open Filter OMA.S_arxiv_2001_01615

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_01615.main := by
  intro a ε p q
  set c : ℝ := Real.sqrt ((q - p) ^ 2 + (topEdge a ε p) ^ 2)
  have hc_sq : c ^ 2 = (q - p) ^ 2 + (topEdge a ε p) ^ 2 := Real.sq_sqrt (by positivity)
  have hsin_div : Tendsto (fun u : ℝ => Real.sin u / u) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h1 := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using h1
  have hhalf_tend : Tendsto (fun θ : ℝ => θ / 2) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun θ : ℝ => θ / 2) (nhds 0) (nhds (0 / 2)) :=
        (continuous_id.div_const 2).continuousAt.tendsto
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hθ ⊢
      exact div_ne_zero hθ two_ne_zero
  have hsin_half : Tendsto (fun θ : ℝ => Real.sin (θ / 2) / (θ / 2))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := hsin_div.comp hhalf_tend
  have hinv_sin_half : Tendsto (fun θ : ℝ => (θ / 2) / Real.sin (θ / 2))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h := hsin_half.inv₀ one_ne_zero
    simpa [inv_div] using h
  constructor
  · have hcot_diff : Tendsto (fun u : ℝ => (u - Real.sin u * Real.cos u) / u ^ 2)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hsin_sub : Tendsto (fun u : ℝ => (u - Real.sin u) / u)
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
        have h : Tendsto (fun u : ℝ => 1 - Real.sin u / u) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1 - 1)) :=
          tendsto_const_nhds.sub hsin_div
        rw [sub_self] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : u ≠ 0 := hu
        field_simp [hu0]
      have hbound : ∀ u : ℝ, |u - Real.sin u * Real.cos u| ≤ |u| ^ 3 := by
        intro u
        have h2u : 2 * (u - Real.sin u * Real.cos u) = 2 * u - Real.sin (2 * u) := by
          rw [Real.sin_two_mul]; ring
        have hsin_diff : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t ∧ t - Real.sin t ≤ t ^ 3 / 6 := by
          intro t ht
          have h1 : ∀ s : ℝ, 0 ≤ s → 0 ≤ s - Real.sin s := fun s hs => by
            linarith [Real.sin_le hs]
          have h2 : ∀ s : ℝ, 0 ≤ s → 1 - s ^ 2 / 2 ≤ Real.cos s := fun s hs => by
            have hderiv : ∀ x : ℝ, HasDerivAt (fun r => Real.cos r - (1 - r ^ 2 / 2)) (x - Real.sin x) x := by
              intro x
              have ha := Real.hasDerivAt_cos x
              have hpow : HasDerivAt (fun r : ℝ => r ^ 2 / 2) x x := by
                have h := (hasDerivAt_pow 2 x).div_const 2
                have hv : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = x := by norm_num
                rwa [hv] at h
              have hb : HasDerivAt (fun r : ℝ => 1 - r ^ 2 / 2) (-x) x := hpow.const_sub (1 : ℝ)
              have hsub := ha.sub hb
              have hv : -Real.sin x - -x = x - Real.sin x := by ring
              rwa [hv] at hsub
            have hmono : MonotoneOn (fun r => Real.cos r - (1 - r ^ 2 / 2)) (Set.Ici 0) :=
              monotoneOn_of_deriv_nonneg (convex_Ici 0)
                (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
                (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
                (fun x hx => by rw [(hderiv x).deriv]; exact h1 x (le_of_lt (by simpa [interior_Ici] using hx)))
            have h0 := hmono (Set.mem_Ici.mpr le_rfl) hs hs
            simpa using h0
          have hderiv3 : ∀ x : ℝ, HasDerivAt (fun r => r ^ 3 / 6 - (r - Real.sin r))
              (Real.cos x - (1 - x ^ 2 / 2)) x := by
            intro x
            have ha : HasDerivAt (fun r : ℝ => r ^ 3 / 6) (x ^ 2 / 2) x := by
              have h := (hasDerivAt_pow 3 x).div_const 6
              have hv : ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 = x ^ 2 / 2 := by norm_num; ring
              rwa [hv] at h
            have hb : HasDerivAt (fun r : ℝ => r - Real.sin r) (1 - Real.cos x) x :=
              (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
            have hsub := ha.sub hb
            have hv : x ^ 2 / 2 - (1 - Real.cos x) = Real.cos x - (1 - x ^ 2 / 2) := by ring
            rwa [hv] at hsub
          have hmono3 : MonotoneOn (fun r => r ^ 3 / 6 - (r - Real.sin r)) (Set.Ici 0) :=
            monotoneOn_of_deriv_nonneg (convex_Ici 0)
              (fun x _ => (hderiv3 x).continuousAt.continuousWithinAt)
              (fun x _ => (hderiv3 x).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                rw [(hderiv3 x).deriv]
                have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
                linarith [h2 x hx0])
          have h0 := hmono3 (Set.mem_Ici.mpr le_rfl) ht ht
          simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.sin_zero, sub_zero] at h0
          exact ⟨h1 t ht, by linarith⟩
        have h2u_abs : |2 * u - Real.sin (2 * u)| ≤ |2 * u| ^ 3 / 6 := by
          rcases le_total 0 u with hu | hu
          · have h := hsin_diff (2 * u) (by linarith)
            rw [abs_of_nonneg h.1, abs_of_nonneg (by linarith : 0 ≤ 2 * u)]
            exact h.2
          · have h := hsin_diff (-(2 * u)) (by linarith)
            have heq : 2 * u - Real.sin (2 * u) = -(-(2 * u) - Real.sin (-(2 * u))) := by
              rw [Real.sin_neg]; ring
            rw [heq, abs_neg, abs_of_nonneg h.1, abs_of_nonpos (by linarith : 2 * u ≤ 0)]
            exact h.2
        have hdiv2 : |u - Real.sin u * Real.cos u| = |2 * u - Real.sin (2 * u)| / 2 := by
          have : |2 * (u - Real.sin u * Real.cos u)| = 2 * |u - Real.sin u * Real.cos u| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [h2u] at this
          linarith
        have hcube : |2 * u| ^ 3 = 8 * |u| ^ 3 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_pow]
          ring
        rw [hcube] at h2u_abs
        have hnonneg : 0 ≤ |u| ^ 3 := by positivity
        linarith
      refine squeeze_zero_norm' (a := fun u => |u|) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : u ≠ 0 := hu
        rw [Real.norm_eq_abs, abs_div, abs_pow]
        have hpos : 0 < |u| ^ 2 := sq_pos_of_pos (abs_pos.mpr hu0)
        rw [div_le_iff₀ hpos]
        calc |u - Real.sin u * Real.cos u| ≤ |u| ^ 3 := hbound u
          _ = |u| * |u| ^ 2 := by ring
      · have h : Tendsto (fun u : ℝ => |u|) (nhds 0) (nhds |0|) :=
          continuous_abs.continuousAt.tendsto
        simpa using h.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun θ : ℝ =>
        (c ^ 2 / 4) * (((θ / 2 - Real.sin (θ / 2) * Real.cos (θ / 2)) / (θ / 2) ^ 2) *
          ((θ / 2) / Real.sin (θ / 2)) ^ 2))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((c ^ 2 / 4) * (0 * 1 ^ 2))) :=
      tendsto_const_nhds.mul ((hcot_diff.comp hhalf_tend).mul (hinv_sin_half.pow 2))
    simp only [zero_mul, mul_zero] at hprod
    refine hprod.congr' ?_
    have hsmall : ∀ᶠ θ : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, θ ∈ Set.Ioo (-Real.pi) Real.pi ∧ θ ≠ 0 := by
      have hopen : Set.Ioo (-Real.pi) Real.pi ∈ nhds (0 : ℝ) :=
        Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with θ h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [hsmall] with θ ⟨⟨hgt, hlt⟩, hθ0⟩
    have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
      rcases lt_or_gt_of_ne hθ0 with hneg | hpos
      · have : Real.sin (-(θ / 2)) > 0 :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_neg] at this
        linarith
      · have : Real.sin (θ / 2) > 0 :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        linarith
    have hhalf_ne : θ / 2 ≠ 0 := div_ne_zero hθ0 two_ne_zero
    have hrad : radius a ε p q θ ^ 2 = c ^ 2 / (4 * Real.sin (θ / 2) ^ 2) := by
      unfold radius
      rw [div_pow, Real.sq_sqrt (by positivity), ← hc_sq]
      ring
    rw [hrad, Real.cot_eq_cos_div_sin, ← hc_sq]
    field_simp [hsin_ne, hhalf_ne]
  · have hlim2 : Tendsto (fun θ : ℝ => c * ((θ / 2) / Real.sin (θ / 2)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (c * 1)) :=
      tendsto_const_nhds.mul hinv_sin_half
    rw [mul_one] at hlim2
    refine hlim2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ _
    unfold radius
    ring
