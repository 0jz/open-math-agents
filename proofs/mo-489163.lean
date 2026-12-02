import OMAStatements.S_mo_489163

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_489163.main := by
  intro Ω _ μ _ X Y a b ha hb hnn hID hab
  set f : Ω → ℝ := fun ω => max (X ω) (Y ω) with hf
  set g : Ω → ℝ := fun ω => a * X ω + b * Y ω with hg
  have hle : g ≤ᵐ[μ] f := by
    filter_upwards [hnn] with ω hω
    obtain ⟨hx, hy⟩ := hω
    show a * X ω + b * Y ω ≤ max (X ω) (Y ω)
    have h1 : X ω ≤ max (X ω) (Y ω) := le_max_left _ _
    have h2 : Y ω ≤ max (X ω) (Y ω) := le_max_right _ _
    have h3 : 0 ≤ max (X ω) (Y ω) := le_trans hx h1
    nlinarith
  have hφ := hID.comp Real.continuous_arctan.measurable
  have hbound : ∀ t : ℝ, ‖Real.arctan t‖ ≤ Real.pi / 2 := by
    intro t
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩
  have hIf : Integrable (Real.arctan ∘ f) μ :=
    Integrable.of_bound hφ.aemeasurable_fst.aestronglyMeasurable (Real.pi / 2)
      (ae_of_all _ fun ω => hbound _)
  have hIg : Integrable (Real.arctan ∘ g) μ :=
    Integrable.of_bound hφ.aemeasurable_snd.aestronglyMeasurable (Real.pi / 2)
      (ae_of_all _ fun ω => hbound _)
  have hle' : (Real.arctan ∘ g) ≤ᵐ[μ] (Real.arctan ∘ f) :=
    hle.mono fun ω h => Real.arctan_strictMono.monotone h
  have hint : ∫ ω, (Real.arctan ∘ g) ω ∂μ = ∫ ω, (Real.arctan ∘ f) ω ∂μ :=
    hφ.integral_eq.symm
  have heq := (integral_eq_iff_of_ae_le hIg hIf hle').mp hint
  have hfg : g =ᵐ[μ] f := heq.mono fun ω h => Real.arctan_injective h
  have hpt : ∀ᵐ ω ∂μ, X ω = Y ω := by
    filter_upwards [hnn, hfg] with ω hω h
    obtain ⟨hx, hy⟩ := hω
    have h' : a * X ω + b * Y ω = max (X ω) (Y ω) := h
    rcases lt_trichotomy (X ω) (Y ω) with hxy | hxy | hxy
    · rw [max_eq_right hxy.le] at h'
      nlinarith [mul_lt_mul_of_pos_left hxy ha]
    · exact hxy
    · rw [max_eq_left hxy.le] at h'
      nlinarith [mul_lt_mul_of_pos_left hxy hb]
  refine ⟨hpt, fun hab' => ?_⟩
  filter_upwards [hpt, hfg] with ω hxy h
  have h' : a * X ω + b * Y ω = max (X ω) (Y ω) := h
  rw [← hxy, max_self] at h'
  have h2 : (1 - (a + b)) * X ω = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (by linarith)
  · exact h3
