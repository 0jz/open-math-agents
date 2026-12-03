import OMAStatements.S_mo_314092

namespace OMA.X_mo_314092

open Matrix OMA.S_mo_314092
open scoped ContDiff

/-- the metric `dr² + exp(2eʳ) dθ²` on `ℝ²`, coordinates `(r, θ) = (x 0, x 1)`. -/
noncomputable def gM (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![1, Real.exp (2 * Real.exp (x 0))]

/-- the function `u = eʳ`. -/
noncomputable def uM (x : Fin 2 → ℝ) : ℝ := Real.exp (x 0)

theorem g_smooth (i j : Fin 2) : ContDiff ℝ ∞ (fun x => gM x i j) := by
  fin_cases i <;> fin_cases j <;> simp [gM] <;> fun_prop

theorem g_posDef (x : Fin 2 → ℝ) : (gM x).PosDef := by
  unfold gM
  rw [posDef_diagonal_iff]
  intro i
  fin_cases i <;> simp [Real.exp_pos]

theorem det_g (x : Fin 2 → ℝ) : (gM x).det = Real.exp (2 * Real.exp (x 0)) := by
  simp [gM, det_diagonal, Fin.prod_univ_two]

theorem sqrt_det (x : Fin 2 → ℝ) : Real.sqrt (gM x).det = Real.exp (Real.exp (x 0)) := by
  rw [det_g, show 2 * Real.exp (x 0) = Real.exp (x 0) + Real.exp (x 0) by ring, Real.exp_add]
  exact Real.sqrt_mul_self (le_of_lt (Real.exp_pos _))

theorem inv_g (x : Fin 2 → ℝ) :
    (gM x)⁻¹ = diagonal ![1, Real.exp (-(2 * Real.exp (x 0)))] := by
  apply inv_eq_left_inv
  unfold gM
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [← Real.exp_add]

theorem pd_comp0 (F F' : ℝ → ℝ) (hF : ∀ t, HasDerivAt F (F' t) t) (j : Fin 2) (y : Fin 2 → ℝ) :
    pd (fun y : Fin 2 → ℝ => F (y 0)) j y = F' (y 0) * (Pi.single j (1 : ℝ) : Fin 2 → ℝ) 0 := by
  unfold pd
  have h : HasFDerivAt (fun y : Fin 2 → ℝ => F (y 0))
      (F' (y 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y :=
    (hF (y 0)).comp_hasFDerivAt y (hasFDerivAt_apply 0 y)
  rw [h.fderiv]
  simp

theorem pd_u (j : Fin 2) (y : Fin 2 → ℝ) :
    pd uM j y = Real.exp (y 0) * (Pi.single j (1 : ℝ) : Fin 2 → ℝ) 0 :=
  pd_comp0 Real.exp Real.exp (fun t => Real.hasDerivAt_exp t) j y

theorem lap_u (x : Fin 2 → ℝ) :
    laplacian gM uM x = Real.exp (x 0) * Real.exp (x 0) + Real.exp (x 0) := by
  unfold laplacian
  have f0 : (fun y => Real.sqrt (gM y).det * ∑ j, (gM y)⁻¹ 0 j * pd uM j y)
      = fun y : Fin 2 → ℝ => Real.exp (Real.exp (y 0)) * Real.exp (y 0) := by
    funext y
    rw [sqrt_det, inv_g]
    simp [Fin.sum_univ_two, diagonal_apply, pd_u]
  have f1 : (fun y => Real.sqrt (gM y).det * ∑ j, (gM y)⁻¹ 1 j * pd uM j y)
      = fun _ : Fin 2 → ℝ => (0 : ℝ) := by
    funext y
    rw [inv_g]
    simp [Fin.sum_univ_two, diagonal_apply, pd_u]
  rw [Fin.sum_univ_two, f0, f1]
  have hd : ∀ t, HasDerivAt (fun t => Real.exp (Real.exp t) * Real.exp t)
      (Real.exp (Real.exp t) * Real.exp t * Real.exp t + Real.exp (Real.exp t) * Real.exp t) t :=
    fun t => ((Real.hasDerivAt_exp t).exp).mul (Real.hasDerivAt_exp t)
  rw [pd_comp0 _ _ hd 0 x, sqrt_det]
  have h0 : pd (fun _ : Fin 2 → ℝ => (0 : ℝ)) 1 x = 0 := by
    unfold pd
    simp
  rw [h0]
  have hp := Real.exp_pos (Real.exp (x 0))
  simp only [Pi.single_eq_same]
  field_simp
  ring


theorem quad (x d : Fin 2 → ℝ) :
    ∑ i, ∑ j, gM x i j * d i * d j = d 0 * d 0 + Real.exp (2 * Real.exp (x 0)) * (d 1 * d 1) := by
  simp [gM, Fin.sum_univ_two, diagonal_apply]
  ring

theorem one_le_e (a : ℝ) : 1 ≤ Real.exp (2 * Real.exp a) := by
  apply Real.one_le_exp
  have := Real.exp_pos a
  linarith

theorem lower (γ : ℝ → Fin 2 → ℝ) (hγ : ContDiff ℝ 1 γ) (k : Fin 2) :
    |γ 1 k - γ 0 k| ≤ curveLength gM γ := by
  unfold curveLength
  simp_rw [quad]
  have hd : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hc : Continuous γ := hγ.continuous
  have hdk : Continuous (fun t => deriv γ t k) := (continuous_apply k).comp hd
  have hd0 : Continuous (fun t => deriv γ t 0) := (continuous_apply 0).comp hd
  have hd1 : Continuous (fun t => deriv γ t 1) := (continuous_apply 1).comp hd
  have hc0 : Continuous (fun t => γ t 0) := (continuous_apply 0).comp hc
  have hFTC : ∫ t in (0 : ℝ)..1, deriv γ t k = γ 1 k - γ 0 k := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => γ t k)
    · intro t _
      have h := ((hγ.differentiable one_ne_zero) t).hasDerivAt
      exact hasDerivAt_pi.1 h k
    · exact hdk.intervalIntegrable 0 1
  rw [← hFTC]
  refine le_trans (intervalIntegral.abs_integral_le_integral_abs zero_le_one) ?_
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (continuous_abs.comp hdk).intervalIntegrable 0 1
  · have : Continuous (fun t => Real.sqrt (deriv γ t 0 * deriv γ t 0 +
        Real.exp (2 * Real.exp (γ t 0)) * (deriv γ t 1 * deriv γ t 1))) := by fun_prop
    exact this.intervalIntegrable 0 1
  · intro t _
    apply Real.abs_le_sqrt
    have he := one_le_e (γ t 0)
    have h0 := mul_self_nonneg (deriv γ t 0)
    have h1 := mul_self_nonneg (deriv γ t 1)
    fin_cases k
    · simp only [Fin.zero_eta]
      nlinarith
    · simp only [Fin.mk_one]
      nlinarith

/-- the straight segment from `x` to `y`. -/
def seg (x y : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ := x + t • (y - x)

theorem seg_smooth (x y : Fin 2 → ℝ) : ContDiff ℝ 1 (seg x y) := by
  unfold seg
  fun_prop

theorem seg_deriv (x y : Fin 2 → ℝ) (t : ℝ) : deriv (seg x y) t = y - x := by
  have h : HasDerivAt (seg x y) ((1 : ℝ) • (y - x)) t :=
    ((hasDerivAt_id t).smul_const (y - x)).const_add x
  rw [h.deriv, one_smul]

theorem seg_mem (x y : Fin 2 → ℝ) :
    curveLength gM (seg x y) ∈ {L : ℝ | ∃ γ : ℝ → Fin 2 → ℝ, ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧
      curveLength gM γ = L} :=
  ⟨seg x y, seg_smooth x y, by simp [seg], by simp [seg], rfl⟩

theorem norm_le_rdist (x y : Fin 2 → ℝ) : ‖y - x‖ ≤ rdist gM x y := by
  unfold rdist
  apply le_csInf ⟨_, seg_mem x y⟩
  rintro L ⟨γ, hγ, h0, h1, rfl⟩
  have hL : 0 ≤ curveLength gM γ := le_trans (abs_nonneg _) (lower γ hγ 0)
  rw [pi_norm_le_iff_of_nonneg hL]
  intro k
  have := lower γ hγ k
  rw [h0, h1] at this
  simpa [Real.norm_eq_abs] using this

theorem length_nonneg (γ : ℝ → Fin 2 → ℝ) : 0 ≤ curveLength gM γ := by
  unfold curveLength
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t _
  exact Real.sqrt_nonneg _

theorem rdist_le (x y : Fin 2 → ℝ) (M : ℝ) (hx : x 0 ≤ M) (hy : y 0 ≤ M) :
    rdist gM x y ≤ Real.sqrt (1 + Real.exp (2 * Real.exp M)) * ‖y - x‖ := by
  unfold rdist
  refine le_trans (csInf_le ⟨0, ?_⟩ (seg_mem x y)) ?_
  · rintro L ⟨γ, -, -, -, rfl⟩
    exact length_nonneg γ
  unfold curveLength
  simp_rw [quad, seg_deriv]
  have hcont : Continuous (fun t => Real.sqrt ((y - x) 0 * (y - x) 0 +
      Real.exp (2 * Real.exp (seg x y t 0)) * ((y - x) 1 * (y - x) 1))) := by
    unfold seg
    fun_prop
  have hconst : ∫ t in (0 : ℝ)..1, Real.sqrt (1 + Real.exp (2 * Real.exp M)) * ‖y - x‖
      = Real.sqrt (1 + Real.exp (2 * Real.exp M)) * ‖y - x‖ := by
    simp
  rw [← hconst]
  apply intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
    intervalIntegrable_const
  intro t ht
  have hseg : seg x y t 0 ≤ M := by
    simp only [seg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have := ht.1
    have := ht.2
    nlinarith
  have hE : Real.exp (2 * Real.exp (seg x y t 0)) ≤ Real.exp (2 * Real.exp M) := by
    apply Real.exp_le_exp.2
    have := Real.exp_le_exp.2 hseg
    linarith
  have hv0 : |(y - x) 0| ≤ ‖y - x‖ := by
    have := norm_le_pi_norm (y - x) 0
    simpa [Real.norm_eq_abs] using this
  have hv1 : |(y - x) 1| ≤ ‖y - x‖ := by
    have := norm_le_pi_norm (y - x) 1
    simpa [Real.norm_eq_abs] using this
  have hn : 0 ≤ ‖y - x‖ := norm_nonneg _
  rw [← Real.sqrt_sq hn, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have a0 : (y - x) 0 * (y - x) 0 ≤ ‖y - x‖ ^ 2 := by
    have := abs_mul_abs_self ((y - x) 0)
    nlinarith [abs_nonneg ((y - x) 0)]
  have a1 : (y - x) 1 * (y - x) 1 ≤ ‖y - x‖ ^ 2 := by
    have := abs_mul_abs_self ((y - x) 1)
    nlinarith [abs_nonneg ((y - x) 1)]
  have hE0 : 0 ≤ Real.exp (2 * Real.exp (seg x y t 0)) := le_of_lt (Real.exp_pos _)
  have h11 := mul_self_nonneg ((y - x) 1)
  nlinarith

theorem complete : IsComplete gM := by
  intro s hs
  have hC : CauchySeq s := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun m hm k hk => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (norm_le_rdist (s k) (s m)) (hN k hk m hm)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨x, ?_⟩
  have hn : Filter.Tendsto (fun k => ‖x - s k‖) Filter.atTop (nhds 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hx)
    simpa [norm_sub_rev] using this
  set C := Real.sqrt (1 + Real.exp (2 * Real.exp (|x 0| + 1))) with hCdef
  have hup : Filter.Tendsto (fun k => C * ‖x - s k‖) Filter.atTop (nhds 0) := by
    simpa using hn.const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · exact Filter.Eventually.of_forall (fun k => le_trans (norm_nonneg _) (norm_le_rdist (s k) x))
  · have hev : ∀ᶠ k in Filter.atTop, ‖x - s k‖ < 1 := hn.eventually (gt_mem_nhds one_pos)
    filter_upwards [hev] with k hk
    apply rdist_le
    · have h1 := norm_le_pi_norm (x - s k) 0
      simp only [Pi.sub_apply, Real.norm_eq_abs] at h1
      have := le_abs_self (x 0)
      have := abs_sub_lt_iff.1 (lt_of_le_of_lt h1 hk)
      linarith
    · have := le_abs_self (x 0)
      linarith

end OMA.X_mo_314092

open OMA.S_mo_314092 OMA.X_mo_314092 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314092.main) := by
  intro h
  have hu : ContDiff ℝ 2 uM := by
    unfold uM
    fun_prop
  have hineq : ∀ x, uM x ^ 2 ≤ laplacian gM uM x := by
    intro x
    rw [lap_u]
    unfold uM
    nlinarith [Real.exp_pos (x 0)]
  have h0 := h 2 gM g_smooth g_posDef complete uM hu (fun x => le_of_lt (Real.exp_pos _)) hineq 0
  unfold uM at h0
  exact absurd h0 (ne_of_gt (Real.exp_pos _))
