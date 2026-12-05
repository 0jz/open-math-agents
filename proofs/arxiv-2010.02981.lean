import OMAStatements.S_arxiv_2010_02981
import Mathlib

open MeasureTheory Set

lemma OMA.beta_real (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Set.Ioo (0:ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have h := ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb
  rw [ProbabilityTheory.beta] at h
  rw [h, Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num),
      ← integral_Ioc_eq_integral_Ioo, ← RCLike.re_to_complex, ← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun x ⟨hx1, hx₂⟩ ↦ ?_
    norm_cast
    rw [← Complex.ofReal_cpow, ← Complex.ofReal_cpow, RCLike.re_to_complex,
      Complex.re_mul_ofReal, Complex.ofReal_re]
    all_goals linarith
  convert! Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by simp), IntegrableOn]

lemma OMA.radial (d : ℕ) (γ : ℝ) (hd : 0 < d) (hγ : 0 ≤ γ) :
    ∫ y in Ioi (0:ℝ), y ^ (d - 1) • OMA.S_arxiv_2010_02981.negativeMoment γ (y ^ 2) =
      1 / 2 * (Real.Gamma ((d:ℝ) / 2) * Real.Gamma (γ + 1) / Real.Gamma ((d:ℝ) / 2 + (γ + 1))) := by
  have hd' : (0:ℝ) < (d:ℝ) / 2 := by positivity
  rw [← OMA.beta_real ((d:ℝ) / 2) (γ + 1) hd' (by linarith)]
  have key := integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ => u ^ ((d:ℝ) / 2 - 1) * OMA.S_arxiv_2010_02981.negativeMoment γ u)
    (p := 2) (by norm_num)
  have e1 : ∫ y in Ioi (0:ℝ), (fun u : ℝ => u ^ ((d:ℝ) / 2 - 1) *
        OMA.S_arxiv_2010_02981.negativeMoment γ u) y =
      ∫ x in Set.Ioo (0:ℝ) 1, x ^ ((d:ℝ) / 2 - 1) * (1 - x) ^ (γ + 1 - 1) := by
    rw [← Set.Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    simp only [Set.indicator, Set.mem_Iio, OMA.S_arxiv_2010_02981.negativeMoment]
    split_ifs <;> simp
  rw [← e1, ← key, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : (0:ℝ) < x := hx
  have h2 : x ^ (2:ℝ) = x ^ 2 := by
    rw [← Real.rpow_natCast]; norm_num
  have h3 : (x ^ (2:ℝ)) ^ ((d:ℝ) / 2 - 1) = x ^ ((d:ℝ) - 2) := by
    rw [← Real.rpow_mul hx0.le]; congr 1; ring
  have h4 : x ^ (d - 1) = x ^ ((d:ℝ) - 1) := by
    rw [← Real.rpow_natCast]; congr 1
    rw [Nat.cast_sub hd]; simp
  have h5 : x ^ ((d:ℝ) - 1) = x ^ ((2:ℝ) - 1) * x ^ ((d:ℝ) - 2) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  simp only [smul_eq_mul]
  rw [h3, h4, h5, h2]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_02981.main := by
  intro d γ hd hγ _ _
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have h1 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun y : ℝ => OMA.S_arxiv_2010_02981.negativeMoment γ (y ^ 2))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  rw [hfin] at h1
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) =
      Real.pi ^ ((d:ℝ) / 2) / Real.Gamma ((d:ℝ) / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
    rw [ENNReal.toReal_ofReal (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  rw [h1, hvol, OMA.radial d γ hd hγ]
  have hd' : (0:ℝ) < (d:ℝ) / 2 := by positivity
  have hG : Real.Gamma ((d:ℝ) / 2 + 1) = (d:ℝ) / 2 * Real.Gamma ((d:ℝ) / 2) :=
    Real.Gamma_add_one hd'.ne'
  have hGpos : 0 < Real.Gamma ((d:ℝ) / 2) := Real.Gamma_pos_of_pos hd'
  have hBpos : 0 < Real.Gamma (γ + (d:ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hP : 0 < Real.pi ^ ((d:ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hPP : Real.pi ^ d = Real.pi ^ ((d:ℝ) / 2) * Real.pi ^ ((d:ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_natCast]; congr 1; ring
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  rw [hG, mul_pow, hPP, show (d:ℝ) / 2 + (γ + 1) = γ + (d:ℝ) / 2 + 1 by ring]
  simp only [nsmul_eq_mul, smul_eq_mul]
  field_simp
