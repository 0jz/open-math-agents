import OMAStatements.S_mo_369299
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369299.main := by
  intro E _ _ _ τ hτ v hLip hC1 hcont X Y c hX hY x
  obtain ⟨K, hK⟩ := hLip
  have hcc : Continuous c := continuous_projIcc
  have hc : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) τ), c t = ⟨t, ht⟩ :=
    fun t ht => Set.projIcc_of_mem hτ.le ht
  have hV : Continuous (fun p : E × Set.Icc (0 : ℝ) τ => v p.1 p.2) :=
    (continuous_eval (F := C(Set.Icc (0 : ℝ) τ, E))).comp (hK.continuous.prodMap continuous_id)
  have hg : ∀ z, Continuous (fun s : ℝ => v (X z (c s)) (c s)) := fun z =>
    hV.comp (((X z).continuous.comp hcc).prodMk hcc)
  have hLt : ∀ t : Set.Icc (0 : ℝ) τ, LipschitzWith K (fun z => v z t) := fun t =>
    LipschitzWith.of_dist_le_mul fun z w =>
      (ContinuousMap.dist_apply_le_dist t).trans (hK.dist_le_mul z w)
  have hDK : ∀ (t : Set.Icc (0 : ℝ) τ) (w : E), ‖fderiv ℝ (fun z => v z t) w‖ ≤ K := fun t w =>
    norm_fderiv_le_of_lipschitz ℝ (hLt t)
  have hΦ : Continuous (fun s : ℝ => fderiv ℝ (fun z => v z (c s)) (X x (c s))) :=
    hcont.comp (hcc.prodMk ((X x).continuous.comp hcc))
  have hA : Continuous (fun s : ℝ =>
      (fderiv ℝ (fun z => v z (c s)) (X x (c s))).comp (Y x (c s))) :=
    hΦ.clm_comp ((Y x).continuous.comp hcc)
  have hXr : ∀ z t, t ∈ Set.Icc (0 : ℝ) τ →
      X z (c t) = z + ∫ s in (0 : ℝ)..t, v (X z (c s)) (c s) := by
    intro z t ht
    have := hX z (c t)
    rw [hc t ht] at this ⊢
    exact this
  have hYr : ∀ t, t ∈ Set.Icc (0 : ℝ) τ → ∀ h : E, Y x (c t) h = h + ∫ s in (0 : ℝ)..t,
      ((fderiv ℝ (fun z => v z (c s)) (X x (c s))).comp (Y x (c s))) h := by
    intro t ht h
    have := hY x (c t)
    rw [hc t ht] at this ⊢
    rw [this, add_apply,
      ContinuousLinearMap.intervalIntegral_apply (hA.intervalIntegrable _ _)]
    rfl
  -- local names for the integral curves
  obtain ⟨G, hGdef⟩ : ∃ G : E → ℝ → E, ∀ z t,
      G z t = z + ∫ s in (0 : ℝ)..t, v (X z (c s)) (c s) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : E → ℝ → E, ∀ h t, H h t = h + ∫ s in (0 : ℝ)..t,
      ((fderiv ℝ (fun z => v z (c s)) (X x (c s))).comp (Y x (c s))) h := ⟨_, fun _ _ => rfl⟩
  have hGd : ∀ z t, HasDerivAt (G z) (v (X z (c t)) (c t)) t := by
    intro z t
    have : G z = fun t => z + ∫ s in (0 : ℝ)..t, v (X z (c s)) (c s) := funext (hGdef z)
    rw [this]
    exact ((hg z).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add z
  have hHd : ∀ h t, HasDerivAt (H h)
      (((fderiv ℝ (fun z => v z (c t)) (X x (c t))).comp (Y x (c t))) h) t := by
    intro h t
    have : H h = fun t => h + ∫ s in (0 : ℝ)..t,
        ((fderiv ℝ (fun z => v z (c s)) (X x (c s))).comp (Y x (c s))) h := funext (hHdef h)
    rw [this]
    exact ((hA.clm_apply continuous_const).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add h
  have hGX : ∀ z t, t ∈ Set.Icc (0 : ℝ) τ → X z (c t) = G z t := by
    intro z t ht; rw [hGdef]; exact hXr z t ht
  have hHY : ∀ h t, t ∈ Set.Icc (0 : ℝ) τ → Y x (c t) h = H h t := by
    intro h t ht; rw [hHdef]; exact hYr t ht h
  have hG0 : ∀ z, G z 0 = z := by intro z; rw [hGdef]; simp
  have hH0 : ∀ h, H h 0 = h := by intro h; rw [hHdef]; simp
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by have := K.coe_nonneg; linarith
  have hMpos : 0 < Real.exp (((K : ℝ) + 1) * τ) := Real.exp_pos _
  have hexp : ∀ t ∈ Set.Icc (0 : ℝ) τ,
      Real.exp (((K : ℝ) + 1) * (t - 0)) ≤ Real.exp (((K : ℝ) + 1) * τ) := by
    intro t ht
    apply Real.exp_le_exp.2
    have := ht.2
    nlinarith
  -- step 1: Lipschitz dependence
  have step1 : ∀ h : E, ∀ t ∈ Set.Icc (0 : ℝ) τ,
      ‖G (x + h) t - G x t‖ ≤ ‖h‖ * Real.exp (((K : ℝ) + 1) * τ) := by
    intro h t ht
    have gr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun t => G (x + h) t - G x t)
      (f' := fun t => v (X (x + h) (c t)) (c t) - v (X x (c t)) (c t))
      (δ := ‖h‖) (K := (K : ℝ) + 1) (ε := 0) (a := 0) (b := τ)
      (fun t _ => ((hGd (x + h) t).sub (hGd x t)).continuousAt.continuousWithinAt)
      (fun t _ => ((hGd (x + h) t).sub (hGd x t)).hasDerivWithinAt)
      (by simp [hG0])
      (by
        intro t ht
        have ht' : t ∈ Set.Icc (0 : ℝ) τ := ⟨ht.1, ht.2.le⟩
        show ‖v (X (x + h) (c t)) (c t) - v (X x (c t)) (c t)‖ ≤
          ((K : ℝ) + 1) * ‖G (x + h) t - G x t‖ + 0
        rw [← hGX (x + h) t ht', ← hGX x t ht']
        have h1 := (hLt (c t)).dist_le_mul (X (x + h) (c t)) (X x (c t))
        rw [dist_eq_norm, dist_eq_norm] at h1
        have h2 := norm_nonneg (X (x + h) (c t) - X x (c t))
        have h3 : ((K : ℝ) + 1) * ‖X (x + h) (c t) - X x (c t)‖ =
          K * ‖X (x + h) (c t) - X x (c t)‖ + ‖X (x + h) (c t) - X x (c t)‖ := by ring
        linarith)
      t ht
    rw [gronwallBound_ε0] at gr
    exact gr.trans (mul_le_mul_of_nonneg_left (hexp t ht) (norm_nonneg h))
  -- uniform continuity of the derivative near the reference trajectory
  have unif : ∀ ε > 0, ∃ δ0 > 0, ∀ (s : Set.Icc (0 : ℝ) τ) (w : E), ‖w - X x s‖ < δ0 →
      ‖fderiv ℝ (fun z => v z s) w - fderiv ℝ (fun z => v z s) (X x s)‖ ≤ ε := by
    intro ε hε
    have hcomp : IsCompact (Set.range (fun s : Set.Icc (0 : ℝ) τ => (s, X x s))) :=
      isCompact_range (continuous_id.prodMk (X x).continuous)
    have hu := hcomp.uniformContinuousAt_of_continuousAt
      (fun p : Set.Icc (0 : ℝ) τ × E => fderiv ℝ (fun z => v z p.1) p.2)
      (fun a _ => hcont.continuousAt) (Metric.dist_mem_uniformity hε)
    obtain ⟨δ0, hδ0, hsub⟩ := Metric.mem_uniformity_dist.1 hu
    refine ⟨δ0, hδ0, fun s w hw => ?_⟩
    have hd : dist ((s, X x s) : Set.Icc (0 : ℝ) τ × E) (s, w) < δ0 := by
      rw [Prod.dist_eq]
      simp only [dist_self]
      rw [max_lt_iff]
      exact ⟨hδ0, by rwa [dist_eq_norm, norm_sub_rev]⟩
    have := @hsub (s, X x s) (s, w) hd ⟨s, rfl⟩
    have h2 : dist (fderiv ℝ (fun z => v z s) (X x s)) (fderiv ℝ (fun z => v z s) w) < ε := this
    rw [dist_eq_norm, norm_sub_rev] at h2
    exact h2.le
  -- step 2: remainder estimate
  have step2 : ∀ ε > 0, ∀ δ0 > 0, (∀ (s : Set.Icc (0 : ℝ) τ) (w : E), ‖w - X x s‖ < δ0 →
      ‖fderiv ℝ (fun z => v z s) w - fderiv ℝ (fun z => v z s) (X x s)‖ ≤ ε) →
      ∀ h : E, ‖h‖ * Real.exp (((K : ℝ) + 1) * τ) < δ0 → ∀ t ∈ Set.Icc (0 : ℝ) τ,
      ‖G (x + h) t - G x t - H h t‖ ≤
        ε * (‖h‖ * Real.exp (((K : ℝ) + 1) * τ)) * Real.exp (((K : ℝ) + 1) * τ) := by
    intro ε hε δ0 hδ0 hP h hsmall t ht
    have hc0 : 0 ≤ ε * (‖h‖ * Real.exp (((K : ℝ) + 1) * τ)) := by positivity
    have gr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun t => G (x + h) t - G x t - H h t)
      (f' := fun t => v (X (x + h) (c t)) (c t) - v (X x (c t)) (c t) -
        ((fderiv ℝ (fun z => v z (c t)) (X x (c t))).comp (Y x (c t))) h)
      (δ := 0) (K := (K : ℝ) + 1) (ε := ε * (‖h‖ * Real.exp (((K : ℝ) + 1) * τ)))
      (a := 0) (b := τ)
      (fun t _ => (((hGd (x + h) t).sub (hGd x t)).sub (hHd h t)).continuousAt.continuousWithinAt)
      (fun t _ => (((hGd (x + h) t).sub (hGd x t)).sub (hHd h t)).hasDerivWithinAt)
      (by simp [hG0, hH0])
      (by
        intro t ht
        have ht' : t ∈ Set.Icc (0 : ℝ) τ := ⟨ht.1, ht.2.le⟩
        show ‖v (X (x + h) (c t)) (c t) - v (X x (c t)) (c t) -
            ((fderiv ℝ (fun z => v z (c t)) (X x (c t))).comp (Y x (c t))) h‖ ≤
          ((K : ℝ) + 1) * ‖G (x + h) t - G x t - H h t‖ +
            ε * (‖h‖ * Real.exp (((K : ℝ) + 1) * τ))
        have hba : ‖X (x + h) (c t) - X x (c t)‖ ≤ ‖h‖ * Real.exp (((K : ℝ) + 1) * τ) := by
          rw [hGX (x + h) t ht', hGX x t ht']; exact step1 h t ht'
        rw [← hGX (x + h) t ht', ← hGX x t ht', ← hHY h t ht']
        generalize hs : c t = s at *
        generalize ha : X x s = a at *
        generalize hb : X (x + h) s = b at *
        generalize hy : Y x s h = y at *
        have hmvt : ‖(fun z => v z s) b - (fun z => v z s) a -
            (fderiv ℝ (fun z => v z s) a) (b - a)‖ ≤ ε * ‖b - a‖ := by
          refine Convex.norm_image_sub_le_of_norm_fderiv_le' (s := Metric.ball a δ0)
            (fun w _ => ((hC1 s).differentiable (by simp)).differentiableAt)
            (fun w hw => ?_) (convex_ball a δ0) (Metric.mem_ball_self hδ0) ?_
          · have := hP s w (by rw [ha, ← dist_eq_norm]; exact hw)
            rw [ha] at this
            exact this
          · rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_le_of_lt hba hsmall
        have hL : ‖(fderiv ℝ (fun z => v z s) a) (b - a - y)‖ ≤ K * ‖b - a - y‖ :=
          ((fderiv ℝ (fun z => v z s) a).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hDK s a) (norm_nonneg _))
        have hid : v b s - v a s - ((fderiv ℝ (fun z => v z s) a).comp (Y x s)) h =
            ((fun z => v z s) b - (fun z => v z s) a - (fderiv ℝ (fun z => v z s) a) (b - a)) +
              (fderiv ℝ (fun z => v z s) a) (b - a - y) := by
          rw [ContinuousLinearMap.comp_apply, hy, map_sub (fderiv ℝ (fun z => v z s) a) (b - a) y]
          abel
        rw [hid]
        have h4 := norm_nonneg (b - a - y)
        have h5 : ε * ‖b - a‖ ≤ ε * (‖h‖ * Real.exp (((K : ℝ) + 1) * τ)) :=
          mul_le_mul_of_nonneg_left hba hε.le
        have h6 : ((K : ℝ) + 1) * ‖b - a - y‖ = K * ‖b - a - y‖ + ‖b - a - y‖ := by ring
        have h7 := norm_add_le
          ((fun z => v z s) b - (fun z => v z s) a - (fderiv ℝ (fun z => v z s) a) (b - a))
          ((fderiv ℝ (fun z => v z s) a) (b - a - y))
        linarith)
      t ht
    rw [gronwallBound_of_K_ne_0 (by linarith)] at gr
    refine gr.trans ?_
    have e1 := hexp t ht
    have e2 : 1 ≤ Real.exp (((K : ℝ) + 1) * (t - 0)) :=
      Real.one_le_exp (mul_nonneg (by linarith) (by linarith [ht.1]))
    calc 0 * Real.exp (((K : ℝ) + 1) * (t - 0)) +
          ε * (‖h‖ * Real.exp (((K : ℝ) + 1) * τ)) / ((K : ℝ) + 1) *
            (Real.exp (((K : ℝ) + 1) * (t - 0)) - 1)
        = ε * (‖h‖ * Real.exp (((K : ℝ) + 1) * τ)) / ((K : ℝ) + 1) *
            (Real.exp (((K : ℝ) + 1) * (t - 0)) - 1) := by ring
      _ ≤ ε * (‖h‖ * Real.exp (((K : ℝ) + 1) * τ)) * Real.exp (((K : ℝ) + 1) * τ) :=
          mul_le_mul (div_le_self hc0 hK1) (by linarith) (by linarith) hc0
  -- the derivative
  let D : E →L[ℝ] C(Set.Icc (0 : ℝ) τ, E) := LinearMap.mkContinuous
    { toFun := fun h => ⟨fun t => Y x t h, (Y x).continuous.clm_apply continuous_const⟩
      map_add' := fun a b => by ext t; simp
      map_smul' := fun r a => by ext t; simp } ‖Y x‖
    (fun h => (ContinuousMap.norm_le _ (by positivity)).2 fun t =>
      ((Y x t).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right ((Y x).norm_coe_le_norm t) (norm_nonneg h)))
  refine ⟨D, ?_, fun h t => rfl⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε0 hε0
  obtain ⟨δ0, hδ0, hP⟩ := unif (ε0 / (Real.exp (((K : ℝ) + 1) * τ) * Real.exp (((K : ℝ) + 1) * τ)))
    (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : E)
    (show 0 < δ0 / Real.exp (((K : ℝ) + 1) * τ) by positivity)] with h hh
  have hsmall : ‖h‖ * Real.exp (((K : ℝ) + 1) * τ) < δ0 := by
    rw [mem_ball_zero_iff, lt_div_iff₀ hMpos] at hh; exact hh
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  have e : c (t : ℝ) = t := hc t.1 t.2
  have h1 := hGX (x + h) t.1 t.2
  have h2 := hGX x t.1 t.2
  have h3 := hHY h t.1 t.2
  rw [e] at h1 h2 h3
  have key := step2 _ (by positivity) δ0 hδ0 hP h hsmall t.1 t.2
  show ‖X (x + h) t - X x t - Y x t h‖ ≤ ε0 * ‖h‖
  rw [h1, h2, h3]
  refine key.trans (le_of_eq ?_)
  field_simp

