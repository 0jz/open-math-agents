import OMAStatements.S_mo_265241
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265241.main := by
  intro n G z hGo hGc _ hz _ hrot f hf hinv
  have hrotinv : ∀ a : ℂ, ‖a‖ = 1 → ∀ x ∈ G, f (z + a • (x - z)) = f x := by
    intro a ha x hx
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    have hbi : OMA.S_mo_265241.IsBiholomorphism G (OMA.S_mo_265241.rotation z a) := by
      refine ⟨hrot a ha, ?_, OMA.S_mo_265241.rotation z a⁻¹,
        hrot a⁻¹ (by rw [norm_inv, ha, inv_one]), ?_, ?_, ?_⟩
      · apply Differentiable.differentiableOn
        unfold OMA.S_mo_265241.rotation
        fun_prop
      · apply Differentiable.differentiableOn
        unfold OMA.S_mo_265241.rotation
        fun_prop
      · intro y _
        simp only [OMA.S_mo_265241.rotation]
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha0, one_smul, add_sub_cancel]
      · intro y _
        simp only [OMA.S_mo_265241.rotation]
        rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ha0, one_smul, add_sub_cancel]
    have h1 := hinv _ hbi (by simp [OMA.S_mo_265241.rotation]) x hx
    simpa [OMA.S_mo_265241.rotation] using h1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hGo z hz
  have hloc : ∀ x ∈ Metric.ball z ε, f x = f z := by
    intro x hx
    have hxG : x ∈ G := hball hx
    have hxz : ‖x - z‖ < ε := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    have hmem : ∀ a : ℂ, ‖a‖ ≤ 1 → z + a • (x - z) ∈ G := by
      intro a ha
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      calc ‖a‖ * ‖x - z‖ ≤ 1 * ‖x - z‖ := by gcongr
        _ = ‖x - z‖ := one_mul _
        _ < ε := hxz
    have hd : DifferentiableOn ℂ (fun a : ℂ => f (z + a • (x - z)))
        (closure (Metric.ball (0 : ℂ) 1)) := by
      rw [closure_ball _ one_ne_zero]
      intro a ha
      have ha' : ‖a‖ ≤ 1 := by simpa using ha
      have h1 : DifferentiableAt ℂ f (z + a • (x - z)) := (hf _ (hmem a ha')).differentiableAt
      have h2 : DifferentiableAt ℂ (fun a : ℂ => z + a • (x - z)) a := by fun_prop
      exact (DifferentiableAt.comp a h1 h2).differentiableWithinAt
    have hconst : DiffContOnCl ℂ (fun _ : ℂ => f x) (Metric.ball (0 : ℂ) 1) :=
      (differentiable_const _).diffContOnCl
    have heq : Set.EqOn (fun a : ℂ => f (z + a • (x - z))) (fun _ => f x)
        (frontier (Metric.ball (0 : ℂ) 1)) := by
      rw [frontier_ball _ one_ne_zero]
      intro a ha
      have ha' : ‖a‖ = 1 := by simpa using ha
      exact hrotinv a ha' x hxG
    have h3 := Complex.eqOn_closure_of_eqOn_frontier Metric.isBounded_ball hd.diffContOnCl
      hconst heq
    have h0 := h3 (subset_closure (Metric.mem_ball_self one_pos))
    simp only [zero_smul, add_zero] at h0
    exact h0.symm
  have hev : f =ᶠ[nhds z] fun _ => f z := by
    filter_upwards [Metric.ball_mem_nhds z hε] with x hx using hloc x hx
  exact hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hGc hz hev
