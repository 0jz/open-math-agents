import OMAStatements.S_mo_64417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_64417.main := by
  intro n A ev hev
  have hW : ∀ z ∈ OMA.S_mo_64417.numericalRange A, ‖z‖ ≤ ‖A‖ := by
    rintro z ⟨x, hx, rfl⟩
    calc ‖inner ℂ x (A x)‖ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := by gcongr; exact A.le_opNorm x
      _ = ‖A‖ := by rw [hx]; ring
  obtain ⟨x, hx0, hx⟩ := hev
  have hxn : (‖x‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr hx0)
  have hmem : ev ∈ OMA.S_mo_64417.numericalRange A := by
    refine ⟨((‖x‖ : ℂ)⁻¹) • x, norm_smul_inv_norm (𝕜 := ℂ) hx0, ?_⟩
    rw [map_smul, hx]
    have hxx : inner ℂ x x = ((‖x‖ : ℝ) : ℂ) ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; rfl
    simp only [inner_smul_left, inner_smul_right, hxx, map_inv₀, Complex.conj_ofReal]
    field_simp
  have hle : ‖ev‖ ≤ ‖A‖ := hW ev hmem
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨u, hu1, hu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ ((‖ev‖ : ℝ) : ℂ) * u = ev :=
    ⟨_, Complex.norm_exp_ofReal_mul_I _, Complex.norm_mul_exp_arg_mul_I ev⟩
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = ((‖A‖ + ε : ℝ) : ℂ) * u := ⟨_, rfl⟩
  have hpn : ‖p‖ = ‖A‖ + ε := by
    rw [hp, norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpW : p ∉ OMA.S_mo_64417.numericalRange A := fun h => by
    have := hW p h
    linarith
  have hne : OMA.S_mo_64417.numericalRange A ≠ Set.univ := fun h => hpW (h ▸ Set.mem_univ p)
  obtain ⟨y, hy, hyd⟩ := exists_mem_frontier_infDist_compl_eq_dist hmem hne
  have hd : dist ev p = ‖A‖ + ε - ‖ev‖ := by
    rw [dist_eq_norm]
    have h1 : ev - p = ((‖ev‖ - (‖A‖ + ε) : ℝ) : ℂ) * u := by
      rw [hp, Complex.ofReal_sub, sub_mul, hu]
    rw [h1, norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    ring
  calc Metric.infDist ev (frontier (OMA.S_mo_64417.numericalRange A))
      ≤ dist ev y := Metric.infDist_le_dist_of_mem hy
    _ = Metric.infDist ev (OMA.S_mo_64417.numericalRange A)ᶜ := hyd.symm
    _ ≤ dist ev p := Metric.infDist_le_dist_of_mem hpW
    _ = ‖A‖ - ‖ev‖ + ε := by rw [hd]; ring
