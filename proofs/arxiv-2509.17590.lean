import OMAStatements.S_arxiv_2509_17590
import Mathlib

namespace OMA.S_arxiv_2509_17590

private lemma lintegral_Ioi_two_mul_exp (σ : ℝ) (hσ : 0 < σ ^ 2) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (2 * t * Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) =
      ENNReal.ofReal (2 * σ ^ 2) := by
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  have hd : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => -(2 * σ ^ 2) * Real.exp (-(t ^ 2 / (2 * σ ^ 2))))
        (2 * x * Real.exp (-(x ^ 2 / (2 * σ ^ 2)))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / (2 * σ ^ 2))) (-(2 * x / (2 * σ ^ 2))) x :=
      (((hasDerivAt_pow 2 x).div_const (2 * σ ^ 2)).neg).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp _).comp x h1).const_mul (-(2 * σ ^ 2))).congr_deriv
      (by field_simp [hσ0])
  have htend : Tendsto (fun t : ℝ => -(2 * σ ^ 2) * Real.exp (-(t ^ 2 / (2 * σ ^ 2))))
      atTop (nhds 0) := by
    have hsq : Tendsto (fun t : ℝ => -(t ^ 2 / (2 * σ ^ 2))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity))
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (-(2 * σ ^ 2))
  have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ 2 * x * Real.exp (-(x ^ 2 / (2 * σ ^ 2))) :=
    fun x hx => mul_nonneg (by linarith [mem_Ioi.mp hx]) (Real.exp_nonneg _)
  have hint_on : IntegrableOn (fun t : ℝ => 2 * t * Real.exp (-(t ^ 2 / (2 * σ ^ 2))))
      (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x) hnn htend
  have hval : ∫ t in Ioi (0 : ℝ), 2 * t * Real.exp (-(t ^ 2 / (2 * σ ^ 2))) = 2 * σ ^ 2 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg
      (hd 0).continuousAt.continuousWithinAt (fun x _ => hd x) hnn htend
    simpa using h
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnn)), hval]

private lemma sq_max_eq_lintegral (y : ℝ) :
    ENNReal.ofReal ((max y 0) ^ 2) =
      ∫⁻ t in Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) (max y 0)).indicator (fun t => ENNReal.ofReal (2 * t)) t := by
  have hy : 0 ≤ max y 0 := le_max_right y 0
  have hsub : Set.Ioc (0 : ℝ) (max y 0) ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
  rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr hsub]
  have hint : IntegrableOn (fun t : ℝ => 2 * t) (Set.Ioc 0 (max y 0)) volume :=
    (continuous_const.mul continuous_id).integrableOn_Ioc
  have hnn : ∀ t ∈ Set.Ioc (0 : ℝ) (max y 0), 0 ≤ 2 * t := fun t ht => by linarith [ht.1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hnn))]
  congr 1
  rw [← intervalIntegral.integral_of_le hy]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (max y 0), HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    intro t _
    simpa using hasDerivAt_pow 2 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
  ring

private theorem w_main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (σ : ℝ), Measurable X → 0 < σ ^ 2 →
    (∀ l : ℝ, 0 < l → ∫⁻ ω, ENNReal.ofReal (Real.exp (l * X ω)) ∂P ≤
        ENNReal.ofReal (Real.exp (l ^ 2 * σ ^ 2 / 2))) →
    ∀ a : ℝ, 0 < a →
      ∫⁻ ω, ENNReal.ofReal ((max (X ω - a) 0) ^ 2) ∂P ≤
        ENNReal.ofReal (2 * σ ^ 2 * Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) := by
  intro Ω _ P _ X σ hX hσ hmgf a ha
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have : SigmaFinite μ := inferInstance
  have hmeas_set : MeasurableSet {p : Ω × ℝ | a + p.2 ≤ X p.1} :=
    measurableSet_le (measurable_const.add measurable_snd) (hX.comp measurable_fst)
  have hmeas_F : Measurable (fun p : Ω × ℝ =>
      {q : Ω × ℝ | a + q.2 ≤ X q.1}.indicator (fun q => ENNReal.ofReal (2 * q.2)) p) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_snd)).indicator hmeas_set
  have hrew : ∀ ω : Ω, ENNReal.ofReal ((max (X ω - a) 0) ^ 2) =
      ∫⁻ t, {q : Ω × ℝ | a + q.2 ≤ X q.1}.indicator (fun q => ENNReal.ofReal (2 * q.2)) (ω, t) ∂μ := by
    intro ω
    rw [sq_max_eq_lintegral]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hiff : t ∈ Set.Ioc (0 : ℝ) (max (X ω - a) 0) ↔ a + t ≤ X ω := by
      simp only [Set.mem_Ioc, mem_Ioi.mp ht, true_and, le_max_iff]
      constructor
      · rintro (h | h) <;> linarith [mem_Ioi.mp ht]
      · intro h; left; linarith
    by_cases h : a + t ≤ X ω
    · rw [Set.indicator_of_mem (hiff.mpr h)]
      simp only [Set.indicator, Set.mem_ofPred_eq, h, if_true]
    · rw [Set.indicator_of_notMem (mt hiff.mp h)]
      simp only [Set.indicator, Set.mem_ofPred_eq, h, if_false]
  simp_rw [hrew]
  rw [lintegral_lintegral_swap hmeas_F.aemeasurable]
  have htail : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ ω, {q : Ω × ℝ | a + q.2 ≤ X q.1}.indicator (fun q => ENNReal.ofReal (2 * q.2)) (ω, t) ∂P ≤
        ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) *
          ENNReal.ofReal (2 * t * Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hind : (fun ω => {q : Ω × ℝ | a + q.2 ≤ X q.1}.indicator
        (fun q => ENNReal.ofReal (2 * q.2)) (ω, t)) =
        {ω : Ω | a + t ≤ X ω}.indicator (fun _ => ENNReal.ofReal (2 * t)) := by
      ext ω
      by_cases h : a + t ≤ X ω <;> simp [Set.indicator, h]
    rw [hind, lintegral_indicator_const (measurableSet_le measurable_const hX)]
    let l : ℝ := (a + t) / σ ^ 2
    have hl : 0 < l := div_pos (by linarith) hσ
    have hmarkov : ENNReal.ofReal (Real.exp (l * (a + t))) * P {ω | a + t ≤ X ω} ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (l * X ω)) ∂P := by
      have hsub : {ω | a + t ≤ X ω} ⊆
          {ω | ENNReal.ofReal (Real.exp (l * (a + t))) ≤ ENNReal.ofReal (Real.exp (l * X ω))} := by
        intro ω hω
        have hω' : a + t ≤ X ω := hω
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
      have hmono : ENNReal.ofReal (Real.exp (l * (a + t))) * P {ω | a + t ≤ X ω} ≤
          ENNReal.ofReal (Real.exp (l * (a + t))) *
            P {ω | ENNReal.ofReal (Real.exp (l * (a + t))) ≤ ENNReal.ofReal (Real.exp (l * X ω))} := by
        gcongr
      refine le_trans hmono ?_
      exact mul_meas_ge_le_lintegral₀
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hX))).aemeasurable _
    have hP_le : P {ω | a + t ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-((a + t) ^ 2 / (2 * σ ^ 2)))) := by
      have h1 := le_trans hmarkov (hmgf l hl)
      have hpos : ENNReal.ofReal (Real.exp (l * (a + t))) ≠ 0 := by
        simp [Real.exp_pos]
      have htop : ENNReal.ofReal (Real.exp (l * (a + t))) ≠ ⊤ := ENNReal.ofReal_ne_top
      have h2 : P {ω | a + t ≤ X ω} ≤
          ENNReal.ofReal (Real.exp (l ^ 2 * σ ^ 2 / 2)) / ENNReal.ofReal (Real.exp (l * (a + t))) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop), mul_comm]
        exact h1
      refine le_trans h2 ?_
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have heq : l ^ 2 * σ ^ 2 / 2 - l * (a + t) = -((a + t) ^ 2 / (2 * σ ^ 2)) := by
        simp only [l]
        field_simp [hσ.ne']
        ring
      rw [heq]
    calc
      ENNReal.ofReal (2 * t) * P {ω | a + t ≤ X ω}
          ≤ ENNReal.ofReal (2 * t) * ENNReal.ofReal (Real.exp (-((a + t) ^ 2 / (2 * σ ^ 2)))) := by
        gcongr
      _ = ENNReal.ofReal (2 * t * Real.exp (-((a + t) ^ 2 / (2 * σ ^ 2)))) := by
        rw [← ENNReal.ofReal_mul (by linarith)]
      _ ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * σ ^ 2))) *
            (2 * t * Real.exp (-(t ^ 2 / (2 * σ ^ 2))))) := by
        apply ENNReal.ofReal_le_ofReal
        have hmul : Real.exp (-(a ^ 2 / (2 * σ ^ 2))) *
            (2 * t * Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) =
            2 * t * Real.exp (-(a ^ 2 / (2 * σ ^ 2)) + -(t ^ 2 / (2 * σ ^ 2))) := by
          rw [Real.exp_add]; ring
        rw [hmul]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply Real.exp_le_exp.mpr
        have hnum : a ^ 2 + t ^ 2 ≤ (a + t) ^ 2 := by nlinarith
        have hdiv : (a ^ 2 + t ^ 2) / (2 * σ ^ 2) ≤ (a + t) ^ 2 / (2 * σ ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        linarith [show -(a ^ 2 / (2 * σ ^ 2)) + -(t ^ 2 / (2 * σ ^ 2)) =
          -((a ^ 2 + t ^ 2) / (2 * σ ^ 2)) by ring]
      _ = ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) *
            ENNReal.ofReal (2 * t * Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) := by
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  calc
    ∫⁻ t, ∫⁻ ω, {q : Ω × ℝ | a + q.2 ≤ X q.1}.indicator (fun q => ENNReal.ofReal (2 * q.2)) (ω, t) ∂P ∂μ
        ≤ ∫⁻ t, ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) *
            ENNReal.ofReal (2 * t * Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) ∂μ :=
      setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall htail)
    _ = ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (2 * t * Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) := by
      rw [lintegral_const_mul _ (by fun_prop)]
    _ = ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) * ENNReal.ofReal (2 * σ ^ 2) := by
      rw [lintegral_Ioi_two_mul_exp σ hσ]
    _ = ENNReal.ofReal (2 * σ ^ 2 * Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) := by
      rw [mul_comm, ← ENNReal.ofReal_mul (by positivity)]

end OMA.S_arxiv_2509_17590

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_17590.main := OMA.S_arxiv_2509_17590.w_main
