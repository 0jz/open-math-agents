import OMAReductions.R_wp_regularity_of_solutions_of_euler_equations_R1

open OMA.S_wp_regularity_of_solutions_of_euler_equations MeasureTheory Set InnerProductSpace
open scoped ContDiff Pointwise

namespace OMA.EuH1

theorem div_smul (c : ℝ) (f : Vec → Vec) (x : Vec) :
    divergence (fun y => c • f y) x = c * divergence f x := by
  unfold divergence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun y => (c • f y) i) = c • (fun y => f y i) := by
    funext y; simp
  rw [this, fderiv_const_smul_field]
  simp

theorem grad_smul (c : ℝ) (f : Vec → ℝ) (x : Vec) :
    gradient (fun y => c * f y) x = c • gradient f x := by
  unfold gradient
  have : (fun y => c * f y) = c • f := by funext y; simp
  rw [this, fderiv_const_smul_field]
  simp

theorem smul_Ici (M : ℝ) (hM : 0 < M) : M • Ici (0 : ℝ) = Ici 0 := by
  rw [← Set.image_smul]
  have := Set.image_mul_left_Ici hM (0 : ℝ)
  rw [mul_zero] at this
  simpa [smul_eq_mul] using this

theorem zero_sol : EulerGlobalSmoothSolution (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) where
  euler x t _ := by simp [gradient]
  div_free x t _ := by simp [divergence]
  initial_condition x := rfl
  velocity_smooth := contDiffOn_const
  pressure_smooth := contDiffOn_const
  integrable t _ := by simp
  globally_bounded_energy := ⟨1, fun t _ => by simp⟩

theorem scale_sol (u₀ : Vec → Vec) (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ) (M : ℝ) (hM : 0 < M)
    (hs : EulerGlobalSmoothSolution u₀ v p) :
    EulerGlobalSmoothSolution (fun x => M • u₀ x) (fun x t => M • v x (M * t))
      (fun x t => M ^ 2 * p x (M * t)) where
  euler x t ht := by
    have hMt : M * t ≥ 0 := mul_nonneg hM.le ht
    have e := hs.euler x (M * t) hMt
    have h1 : derivWithin (fun s => M • v x (M * s)) (Ici 0) t =
        (M ^ 2) • derivWithin (v x ·) (Ici 0) (M * t) := by
      rw [derivWithin_fun_const_smul_field]
      rw [show (fun s => v x (M * s)) = ((v x ·) <| M * ·) from rfl,
        derivWithin_comp_mul_left, smul_Ici M hM, smul_smul, sq]
    have h2 : fderiv ℝ (fun y => M • v y (M * t)) x = M • fderiv ℝ (v · (M * t)) x := by
      have : (fun y => M • v y (M * t)) = M • (v · (M * t)) := rfl
      rw [this, fderiv_const_smul_field]; rfl
    have h3 := grad_smul (M ^ 2) (p · (M * t)) x
    rw [h1, h2, h3, ContinuousLinearMap.smul_apply, map_smul, smul_smul, ← sq, ← smul_add, e,
      smul_neg]
  div_free x t ht := by
    have := div_smul M (v · (M * t)) x
    rw [this, hs.div_free x (M * t) (mul_nonneg hM.le ht), mul_zero]
  initial_condition x := by simp [hs.initial_condition x]
  velocity_smooth := by
    have hmap : MapsTo (fun z : Vec × ℝ => (z.1, M * z.2)) (univ ×ˢ Ici 0) (univ ×ˢ Ici 0) := by
      rintro ⟨x, t⟩ ⟨-, ht⟩
      exact ⟨mem_univ _, mul_nonneg hM.le ht⟩
    have hlin : ContDiff ℝ ∞ (fun z : Vec × ℝ => (z.1, M * z.2)) :=
      contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
    have := (hs.velocity_smooth.comp hlin.contDiffOn hmap).const_smul M
    exact this
  pressure_smooth := by
    have hmap : MapsTo (fun z : Vec × ℝ => (z.1, M * z.2)) (univ ×ˢ Ici 0) (univ ×ˢ Ici 0) := by
      rintro ⟨x, t⟩ ⟨-, ht⟩
      exact ⟨mem_univ _, mul_nonneg hM.le ht⟩
    have hlin : ContDiff ℝ ∞ (fun z : Vec × ℝ => (z.1, M * z.2)) :=
      contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
    have hcomp := hs.pressure_smooth.comp hlin.contDiffOn hmap
    exact (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Vec × ℝ => M ^ 2) _).mul hcomp
  integrable t ht := by
    have := (hs.integrable (M * t) (mul_nonneg hM.le ht)).const_mul M
    convert this using 2 with x
    rw [norm_smul, Real.norm_of_nonneg hM.le]
  globally_bounded_energy := by
    obtain ⟨E, hE⟩ := hs.globally_bounded_energy
    refine ⟨M ^ 2 * E, fun t ht => ?_⟩
    have h := hE (M * t) (mul_nonneg hM.le ht)
    have : (fun x => ‖M • v x (M * t)‖ ^ 2) = fun x => M ^ 2 * ‖v x (M * t)‖ ^ 2 := by
      funext x; rw [norm_smul, Real.norm_of_nonneg hM.le, mul_pow]
    rw [this, integral_const_mul]
    exact mul_lt_mul_of_pos_left h (by positivity)

theorem scale_init (u₀ : Vec → Vec) (h : InitialVelocityConditionDecay u₀) (c : ℝ) :
    InitialVelocityConditionDecay (fun x => c • u₀ x) where
  div_free x := by rw [div_smul, h.div_free x, mul_zero]
  smooth := h.smooth.const_smul c
  decay m K := by
    obtain ⟨C, hC⟩ := h.decay m K
    refine ⟨|c| * C, fun x => ?_⟩
    rw [iteratedFDeriv_const_smul_apply' (h.smooth.contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

theorem exists_max (u₀ : Vec → Vec) (h : InitialVelocityConditionDecay u₀) :
    ∃ xm : Vec, ∀ y, ‖u₀ y‖ ≤ ‖u₀ xm‖ := by
  by_cases hz : ∀ x, u₀ x = 0
  · exact ⟨0, fun y => by simp [hz]⟩
  push Not at hz
  obtain ⟨x₀, hx₀⟩ := hz
  have ha : 0 < ‖u₀ x₀‖ := norm_pos_iff.mpr hx₀
  obtain ⟨C, hC⟩ := h.decay 0 1
  have hC' : ∀ x, ‖u₀ x‖ ≤ C / (1 + ‖x‖) := by
    intro x; have := hC x; rw [norm_iteratedFDeriv_zero] at this; simpa using this
  have hcont : Continuous fun x => ‖u₀ x‖ := (h.smooth.continuous).norm
  refine hcont.exists_forall_ge' x₀ ?_
  have hev := (tendsto_norm_cocompact_atTop (E := Vec)).eventually_ge_atTop (C / ‖u₀ x₀‖)
  filter_upwards [hev] with x hx
  have hCpos : 0 ≤ C := by
    have := hC' x₀
    have hd : 0 < 1 + ‖x₀‖ := by positivity
    by_contra hneg; push Not at hneg
    have : C / (1 + ‖x₀‖) < 0 := div_neg_of_neg_of_pos hneg hd
    linarith [norm_nonneg (u₀ x₀)]
  calc ‖u₀ x‖ ≤ C / (1 + ‖x‖) := hC' x
    _ ≤ C / (C / ‖u₀ x₀‖) := by
        rcases hCpos.eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact div_le_div_of_nonneg_left hCpos (by positivity) (by linarith)
    _ ≤ ‖u₀ x₀‖ := by
        rcases hCpos.eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · rw [div_div_eq_mul_div]; exact le_of_eq (by field_simp)

end OMA.EuH1

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_euler_equations_R1.H1 := by
  intro h u₀ hu
  obtain ⟨xm, hxm⟩ := OMA.EuH1.exists_max u₀ hu
  set M := ‖u₀ xm‖ with hMdef
  rcases (norm_nonneg (u₀ xm)).eq_or_lt with h0 | hM
  · have hz : u₀ = fun _ => 0 := by
      funext y; exact norm_le_zero_iff.mp (by have := hxm y; rw [hMdef] at this; linarith)
    subst hz
    exact ⟨_, _, OMA.EuH1.zero_sol⟩
  set w₀ : Vec → Vec := fun x => M⁻¹ • u₀ x with hw
  have hw0 := OMA.EuH1.scale_init u₀ hu M⁻¹
  obtain ⟨v, p, hs⟩ := h w₀ hw0 (fun x => by
      rw [hw, norm_smul, norm_inv, Real.norm_of_nonneg hM.le]
      exact inv_mul_le_one_of_le₀ (hxm x) hM.le)
    ⟨xm, by rw [hw, norm_smul, norm_inv, Real.norm_of_nonneg hM.le, ← hMdef, inv_mul_cancel₀ hM.ne']⟩
  have hsol := OMA.EuH1.scale_sol w₀ v p M hM hs
  have hu₀ : (fun x => M • w₀ x) = u₀ := by
    funext x; rw [hw, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
  rw [hu₀] at hsol
  exact ⟨_, _, hsol⟩
