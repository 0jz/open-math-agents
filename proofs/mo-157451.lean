import OMAStatements.S_mo_157451
import Mathlib

open MeasureTheory Set in
theorem OMA.W247.aux.{u} : ∀ (X : Type u) [MeasurableSpace X] (μ σ : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure σ] (u q : ℝ → X → ℝ),
    OMA.S_mo_157451.HeatFlow μ σ u q →
    (∃ a > 0, ∃ S : Set X, MeasurableSet S ∧ 0 < μ.real S ∧
      ∀ x ∈ S, a ≤ u 0 x) →
    ¬ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ≥ 0, ∀ x, u t x ≤ C * Real.exp (-c*t) := by
  intro X _ μ σ _ _ u q hF hS hdec
  obtain ⟨hu0, hq0, hum, hflow⟩ := hF
  obtain ⟨a, ha, S, hSm, hμS, hSa⟩ := hS
  obtain ⟨C, c, hC, hc, hdec⟩ := hdec
  set K : ℝ := C * σ.real univ / 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set B : ℝ := μ.real univ * Real.log (C + 1) - μ.real S * Real.log a + K / c with hB
  set T : ℝ := (|B| + 1) / (μ.real S * c) with hT
  have hT0 : 0 < T := by positivity
  set ε : ℝ := Real.exp (-c * T) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hlogε : Real.log ε = -c * T := Real.log_exp _
  have hFG : ∀ r ≥ (0:ℝ), HasDerivAt (fun r => -Real.log (r + ε)) (-(r + ε)⁻¹) r ∧
      HasDerivAt (fun r => -(r + ε)⁻¹) (((r + ε) ^ 2)⁻¹) r := by
    intro r hr
    have hne : r + ε ≠ 0 := by positivity
    have h1 : HasDerivAt (fun r : ℝ => r + ε) 1 r := (hasDerivAt_id r).add_const ε
    refine ⟨?_, ?_⟩
    · have e : HasDerivAt (fun r => -Real.log (r + ε)) (-(1 / (r + ε))) r := (h1.log hne).neg
      convert e using 1
      rw [one_div]
    · have e : HasDerivAt (fun r => -(r + ε)⁻¹) (-(-1 / (r + ε) ^ 2)) r := (h1.inv hne).neg
      convert e using 1
      ring
  obtain ⟨hcont, hderiv⟩ := hflow (fun r => -Real.log (r + ε)) (fun r => -(r + ε)⁻¹)
    (fun r => ((r + ε) ^ 2)⁻¹) hFG
  have hexp1 : ∀ t ≥ (0:ℝ), Real.exp (-c * t) ≤ 1 := by
    intro t ht
    rw [Real.exp_le_one_iff]
    nlinarith
  have hint : ∀ t ≥ (0:ℝ), Integrable (fun x => -Real.log (u t x + ε)) μ := by
    intro t ht
    have hm : Measurable (fun x => -Real.log (u t x + ε)) :=
      (Real.measurable_log.comp ((hum t ht).add_const ε)).neg
    refine Integrable.of_bound hm.aestronglyMeasurable (|Real.log ε| + |Real.log (C + 1)|)
      (Filter.Eventually.of_forall fun x => ?_)
    have h1 : ε ≤ u t x + ε := by linarith [hu0 t ht x]
    have h2 : u t x + ε ≤ C + 1 := by
      have := hdec t ht x
      have h3 := hexp1 t ht
      have h4 := hexp1 T hT0.le
      nlinarith
    have h5 := Real.log_le_log hε0 h1
    have h6 := Real.log_le_log (by linarith) h2
    rw [Real.norm_eq_abs, abs_neg]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [neg_abs_le (Real.log ε), abs_nonneg (Real.log (C + 1))]
    · linarith [le_abs_self (Real.log (C + 1)), abs_nonneg (Real.log ε)]
  -- derivative bound
  have hD : ∀ t > (0:ℝ),
      -(1/2:ℝ) * ((∫ x, ((u t x + ε) ^ 2)⁻¹ * q t x ∂μ) +
        ∫ x, -(u t x + ε)⁻¹ * (u t x)^2 ∂σ) ≤ K * Real.exp (-c * t) := by
    intro t ht
    have h1 : 0 ≤ ∫ x, ((u t x + ε) ^ 2)⁻¹ * q t x ∂μ :=
      integral_nonneg fun x => mul_nonneg (by positivity) (hq0 t ht.le x)
    have h2 : ∫ x, (u t x + ε)⁻¹ * (u t x)^2 ∂σ ≤ ∫ _x, C * Real.exp (-c * t) ∂σ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
        (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
      · have := hu0 t ht.le x
        show 0 ≤ (u t x + ε)⁻¹ * (u t x)^2
        positivity
      · have h0 := hu0 t ht.le x
        have hpos : 0 < u t x + ε := by linarith
        show (u t x + ε)⁻¹ * (u t x)^2 ≤ C * Real.exp (-c * t)
        have : (u t x + ε)⁻¹ * (u t x)^2 ≤ u t x := by
          rw [inv_mul_le_iff₀ hpos]
          nlinarith
        linarith [hdec t ht.le x]
    rw [integral_const] at h2
    have h3 : ∫ x, -(u t x + ε)⁻¹ * (u t x)^2 ∂σ = -∫ x, (u t x + ε)⁻¹ * (u t x)^2 ∂σ := by
      rw [← integral_neg]
      congr 1
      funext x
      ring
    rw [h3, hK]
    simp only [smul_eq_mul] at h2
    nlinarith
  -- antitone auxiliary function
  set φ : ℝ → ℝ := fun t => ∫ x, -Real.log (u t x + ε) ∂μ with hφ
  have hanti : AntitoneOn (fun t => φ t + K / c * Real.exp (-c * t)) (Ici 0) := by
    have hd : ∀ t > (0:ℝ), HasDerivAt (fun t => φ t + K / c * Real.exp (-c * t))
        (-(1/2:ℝ) * ((∫ x, ((u t x + ε) ^ 2)⁻¹ * q t x ∂μ) +
        ∫ x, -(u t x + ε)⁻¹ * (u t x)^2 ∂σ) + K / c * (Real.exp (-c * t) * (-c))) t := by
      intro t ht
      have e1 : HasDerivAt (fun t : ℝ => -c * t) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      exact (hderiv t ht).add ((e1.exp).const_mul (K / c))
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact hcont.add (by fun_prop)
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd t ht).deriv]
      have := hD t ht
      have e : K / c * (Real.exp (-c * t) * (-c)) = -(K * Real.exp (-c * t)) := by
        field_simp
      linarith
  have hmain := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT0.le) hT0.le
  simp only [mul_zero, Real.exp_zero, mul_one] at hmain
  -- lower bound at T
  have hlow : μ.real univ * (c * T - Real.log (C + 1)) ≤ φ T := by
    have : ∫ _x, (c * T - Real.log (C + 1)) ∂μ ≤ φ T := by
      refine integral_mono (integrable_const _) (hint T hT0.le) fun x => ?_
      have h0 := hu0 T hT0.le x
      have h1 : u T x + ε ≤ (C + 1) * ε := by
        have := hdec T hT0.le x
        rw [hε]; linarith
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_mul (by linarith) hε0.ne', hlogε] at h2
      show c * T - Real.log (C + 1) ≤ -Real.log (u T x + ε)
      linarith
    rw [integral_const] at this
    simpa using this
  -- upper bound at 0
  have hup : φ 0 ≤ μ.real univ * (c * T) - μ.real S * (c * T + Real.log a) := by
    have : φ 0 ≤ ∫ x, ((c * T) - S.indicator (fun _ => c * T + Real.log a) x) ∂μ := by
      refine integral_mono (hint 0 le_rfl)
        ((integrable_const _).sub ((integrable_const _).indicator hSm)) fun x => ?_
      have h0 := hu0 0 le_rfl x
      show -Real.log (u 0 x + ε) ≤ c * T - S.indicator (fun _ => c * T + Real.log a) x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        have := Real.log_le_log ha (show a ≤ u 0 x + ε by linarith [hSa x hx])
        linarith
      · rw [indicator_of_notMem hx]
        have := Real.log_le_log hε0 (show ε ≤ u 0 x + ε by linarith)
        linarith
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator hSm),
      integral_const, integral_indicator hSm, setIntegral_const] at this
    simpa using this
  have hfin : μ.real S * c * T ≤ B := by
    have hKc : K / c * Real.exp (-c * T) ≥ 0 := by positivity
    rw [hB]
    nlinarith
  have hTeq : μ.real S * c * T = |B| + 1 := by
    rw [hT]
    field_simp
  linarith [le_abs_self B]

theorem OMA.solution : type_of% @OMA.S_mo_157451.main := OMA.W247.aux
