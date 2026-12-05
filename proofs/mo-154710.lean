import OMAStatements.S_mo_154710
import Mathlib

open MeasureTheory Set

namespace MO154710

/-- The domain: a two-sided cusp of finite area, star-shaped about the origin. -/
def Om : Set (ℝ × ℝ) := {p | |p.2| * (1 + p.1 ^ 2) < 1}

lemma isOpen_Om : IsOpen Om :=
  isOpen_lt (by fun_prop) (by fun_prop)

lemma measurableSet_Om : MeasurableSet Om := isOpen_Om.measurableSet

lemma zero_mem_Om : ((0 : ℝ), (0 : ℝ)) ∈ Om := by
  simp [Om]

lemma starConvex_Om : StarConvex ℝ ((0 : ℝ), (0 : ℝ)) Om := by
  intro p hp a b ha hb hab
  have hb1 : b ≤ 1 := by linarith
  simp only [Om, mem_setOf_eq] at hp ⊢
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, zero_add]
  have h1 : |b * p.2| = b * |p.2| := by rw [abs_mul, abs_of_nonneg hb]
  have h2 : (b * p.1) ^ 2 ≤ p.1 ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hb hb1)
  calc |b * p.2| * (1 + (b * p.1) ^ 2) ≤ |p.2| * (1 + p.1 ^ 2) := by
        rw [h1]
        apply mul_le_mul _ _ (by positivity) (abs_nonneg _)
        · exact mul_le_of_le_one_left (abs_nonneg _) hb1
        · linarith
    _ < 1 := hp

lemma mem_Om_iff (x y : ℝ) :
    (x, y) ∈ Om ↔ y ∈ Ioo (-(1 + x ^ 2)⁻¹) ((1 + x ^ 2)⁻¹) := by
  have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
  simp only [Om, mem_setOf_eq, mem_Ioo]
  rw [← lt_div_iff₀ h, one_div, abs_lt]

lemma lintegral_Om (φ : ℝ → ENNReal) (hφ : Measurable φ) :
    ∫⁻ p in Om, φ p.1 = ∫⁻ x, φ x * ENNReal.ofReal (2 * (1 + x ^ 2)⁻¹) := by
  rw [← lintegral_indicator measurableSet_Om, Measure.volume_eq_prod, lintegral_prod]
  · refine lintegral_congr fun x => ?_
    have h : ∀ y, Om.indicator (fun p : ℝ × ℝ => φ p.1) (x, y) =
        (Ioo (-(1 + x ^ 2)⁻¹) ((1 + x ^ 2)⁻¹)).indicator (fun _ => φ x) y := by
      intro y
      by_cases hy : y ∈ Ioo (-(1 + x ^ 2)⁻¹) ((1 + x ^ 2)⁻¹)
      · rw [indicator_of_mem hy, indicator_of_mem ((mem_Om_iff x y).mpr hy)]
      · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy ((mem_Om_iff x y).mp h))]
    simp_rw [h]
    rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
    congr 2
    ring
  · exact ((hφ.comp measurable_fst).indicator measurableSet_Om).aemeasurable

lemma volume_Om_lt_top : volume Om < ⊤ := by
  have h := lintegral_Om (fun _ => 1) measurable_const
  simp only [one_mul] at h
  have h2 : ∫⁻ _ in Om, (1 : ENNReal) = volume Om := by simp
  rw [← h2, h]
  have hint : Integrable (fun x : ℝ => 2 * (1 + x ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul 2
  exact hint.lintegral_lt_top

lemma finite_Om : IsFiniteMeasure (volume.restrict Om) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_Om_lt_top⟩

lemma memLp_u : MemLp (fun p : ℝ × ℝ => p.1 ^ 2 * p.2) 2 (volume.restrict Om) := by
  haveI := finite_Om
  refine MemLp.of_bound
    (by fun_prop : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 * p.2)).aestronglyMeasurable 1 ?_
  refine ae_restrict_of_forall_mem measurableSet_Om fun p hp => ?_
  simp only [Om, mem_setOf_eq] at hp
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  nlinarith [abs_nonneg p.2, sq_nonneg p.1]

lemma memLp_lap : MemLp (fun p : ℝ × ℝ => 2 * p.2) 2 (volume.restrict Om) := by
  haveI := finite_Om
  refine MemLp.of_bound
    (by fun_prop : Continuous (fun p : ℝ × ℝ => 2 * p.2)).aestronglyMeasurable 2 ?_
  refine ae_restrict_of_forall_mem measurableSet_Om fun p hp => ?_
  simp only [Om, mem_setOf_eq] at hp
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [abs_nonneg p.2, sq_nonneg p.1, mul_nonneg (abs_nonneg p.2) (sq_nonneg p.1)]

lemma deriv_sq_mul (c : ℝ) : deriv (fun t : ℝ => t ^ 2 * c) = fun t => 2 * t * c := by
  funext t
  simp

lemma deriv_lin (c : ℝ) : deriv (fun t : ℝ => 2 * t * c) = fun _ => 2 * c := by
  funext t
  simp

lemma deriv_lin' (c : ℝ) : deriv (fun t : ℝ => c * t) = fun _ => c := by
  funext t
  simp

lemma lap_eq : (fun p : ℝ × ℝ =>
    iteratedDeriv 2 (fun t : ℝ => t ^ 2 * p.2) p.1 +
    iteratedDeriv 2 (fun t : ℝ => p.1 ^ 2 * t) p.2) = fun p => 2 * p.2 := by
  funext p
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    deriv_sq_mul, deriv_lin, deriv_lin']
  simp

lemma mixed_eq : (fun p : ℝ × ℝ =>
    deriv (fun t : ℝ => deriv (fun s : ℝ => s ^ 2 * t) p.1) p.2) = fun p => 2 * p.1 := by
  funext p
  simp_rw [deriv_sq_mul]
  rw [deriv_lin']

lemma not_memLp : ¬ MemLp (fun p : ℝ × ℝ => 2 * p.1) 2 (volume.restrict Om) := by
  intro h
  have h2 := h.2
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at h2
  have key := lintegral_Om (fun x => ‖2 * x‖ₑ ^ (2 : ENNReal).toReal) (by fun_prop)
  rw [key] at h2
  have hbig : (⊤ : ENNReal) ≤
      ∫⁻ x, ‖2 * x‖ₑ ^ (2 : ENNReal).toReal * ENNReal.ofReal (2 * (1 + x ^ 2)⁻¹) := by
    calc (⊤ : ENNReal) = ∫⁻ _ in Ioi (1 : ℝ), 4 := by
          rw [setLIntegral_const, Real.volume_Ioi]; simp
      _ ≤ ∫⁻ x in Ioi (1 : ℝ),
            ‖2 * x‖ₑ ^ (2 : ENNReal).toReal * ENNReal.ofReal (2 * (1 + x ^ 2)⁻¹) := by
          refine setLIntegral_mono' measurableSet_Ioi fun x hx => ?_
          have hx1 : (1 : ℝ) < x := hx
          have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
          have e : ‖2 * x‖ₑ ^ (2 : ENNReal).toReal * ENNReal.ofReal (2 * (1 + x ^ 2)⁻¹) =
              ENNReal.ofReal ((2 * x) ^ 2 * (2 * (1 + x ^ 2)⁻¹)) := by
            rw [Real.enorm_eq_ofReal_abs, abs_of_pos (by linarith), ENNReal.toReal_ofNat,
              ENNReal.rpow_two, ← ENNReal.ofReal_pow (by linarith),
              ← ENNReal.ofReal_mul (by positivity)]
          rw [e]
          calc (4 : ENNReal) = ENNReal.ofReal 4 := by simp
            _ ≤ _ := by
              apply ENNReal.ofReal_le_ofReal
              rw [show (2 * x) ^ 2 * (2 * (1 + x ^ 2)⁻¹) = 8 * x ^ 2 / (1 + x ^ 2) by
                field_simp; ring, le_div_iff₀ hpos]
              nlinarith
      _ ≤ _ := setLIntegral_le_lintegral _ _
  exact absurd h2 (not_lt.mpr hbig)

end MO154710

theorem OMA.solution : type_of% @OMA.S_mo_154710.main := by
  refine ⟨MO154710.Om, fun q => q.1 ^ 2 * q.2, MO154710.isOpen_Om, ?_, ?_, MO154710.memLp_u,
    ?_, ?_⟩
  · exact (MO154710.starConvex_Om.isPathConnected MO154710.zero_mem_Om).isConnected
  · fun_prop
  · have h := MO154710.memLp_lap
    rw [← MO154710.lap_eq] at h
    exact h
  · have h := MO154710.not_memLp
    rw [← MO154710.mixed_eq] at h
    exact h
