import OMAStatements.S_mo_419894
import Mathlib

namespace OMA419894

open MeasureTheory Set OMA.S_mo_419894

lemma radius_nonneg (z : ℝ × ℝ) : 0 ≤ radius z := Real.sqrt_nonneg _

lemma continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

lemma measurable_radius : Measurable radius := continuous_radius.measurable

lemma measurable_kernel : Measurable kernel := by
  have h := measurable_radius
  unfold kernel
  exact measurable_fst.div (h.pow_const 3)

lemma abs_fst_le_radius (z : ℝ × ℝ) : |z.1| ≤ radius z :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg z.2])

lemma abs_snd_le_radius (z : ℝ × ℝ) : |z.2| ≤ radius z :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg z.1])

lemma radius_neg (z : ℝ × ℝ) : radius (-z) = radius z := by
  unfold radius
  simp

lemma kernel_neg (z : ℝ × ℝ) : kernel (-z) = -kernel z := by
  unfold kernel
  rw [radius_neg]
  simp [neg_div]

lemma radius_half (z : ℝ × ℝ) : radius ((2⁻¹ : ℝ) • z) = radius z / 2 := by
  unfold radius
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (2⁻¹ * z.1) ^ 2 + (2⁻¹ * z.2) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / 2 ^ 2 by ring]
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]

lemma kernel_half (z : ℝ × ℝ) : kernel ((2⁻¹ : ℝ) • z) = 4 * kernel z := by
  unfold kernel
  rw [radius_half]
  simp only [Prod.smul_fst, smul_eq_mul]
  ring

lemma part1 (ε : ℝ) (hε : 0 < ε) (R : ℝ) :
    IntegrableOn kernel {z | ε ≤ radius z ∧ radius z ≤ R} ∧
      ∫ z in {z | ε ≤ radius z ∧ radius z ≤ R}, kernel z = 0 := by
  set A : Set (ℝ × ℝ) := {z | ε ≤ radius z ∧ radius z ≤ R} with hA
  have hAm : MeasurableSet A :=
    (measurableSet_le measurable_const measurable_radius).inter
      (measurableSet_le measurable_radius measurable_const)
  have hfin : volume A ≠ ⊤ := by
    have hsub : A ⊆ Metric.closedBall (0 : ℝ × ℝ) R := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      have h1 := abs_fst_le_radius z
      have h2 := abs_snd_le_radius z
      simp only [Real.norm_eq_abs]
      exact max_le (h1.trans hz.2) (h2.trans hz.2)
    exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
  have hint : IntegrableOn kernel A := by
    refine Measure.integrableOn_of_bounded (M := R / ε ^ 3) hfin
      measurable_kernel.aestronglyMeasurable ?_
    refine (ae_restrict_iff' hAm).2 (Filter.Eventually.of_forall ?_)
    intro z hz
    obtain ⟨h1, h2⟩ := hz
    have hr := radius_nonneg z
    have h3 : ε ^ 3 ≤ radius z ^ 3 := pow_le_pow_left₀ hε.le h1 3
    rw [Real.norm_eq_abs]
    unfold kernel
    rw [abs_div, abs_of_nonneg (pow_nonneg hr 3)]
    exact div_le_div₀ (hr.trans h2) ((abs_fst_le_radius z).trans h2) (pow_pos hε 3) h3
  refine ⟨hint, ?_⟩
  have h1 : ∫ z in A, kernel z = ∫ z, A.indicator kernel z := (integral_indicator hAm).symm
  have h2 : ∀ z, A.indicator kernel (-z) = -(A.indicator kernel z) := by
    intro z
    by_cases hz : z ∈ A
    · have hz' : -z ∈ A := by
        show ε ≤ radius (-z) ∧ radius (-z) ≤ R
        rw [radius_neg]; exact hz
      rw [indicator_of_mem hz', indicator_of_mem hz, kernel_neg]
    · have hz' : -z ∉ A := by
        show ¬ (ε ≤ radius (-z) ∧ radius (-z) ≤ R)
        rw [radius_neg]; exact hz
      rw [indicator_of_notMem hz', indicator_of_notMem hz, neg_zero]
  have h3 : ∫ z, A.indicator kernel z = -∫ z, A.indicator kernel z := by
    calc ∫ z, A.indicator kernel z = ∫ z, A.indicator kernel (-z) :=
          (integral_neg_eq_self _ _).symm
      _ = ∫ z, -(A.indicator kernel z) := by simp only [h2]
      _ = -∫ z, A.indicator kernel z := integral_neg _
  rw [h1]; linarith

lemma part2 (ε : ℝ) (hε : 0 < ε) : ¬ IntegrableOn kernel {z | ε ≤ radius z} := by
  intro h
  set S : Set (ℝ × ℝ) := {z | ε ≤ radius z} with hS
  set T : Set (ℝ × ℝ) := {z | 2 * ε ≤ radius z} with hT
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_radius
  have hTm : MeasurableSet T := measurableSet_le measurable_const measurable_radius
  have hTS : T ⊆ S := by
    intro z hz
    have : 2 * ε ≤ radius z := hz
    show ε ≤ radius z
    linarith
  set f : ℝ × ℝ → ℝ := fun z => |kernel z| with hf
  have hfS : IntegrableOn f S := h.abs
  have hfT : IntegrableOn f T := hfS.mono_set hTS
  have key : ∀ z, S.indicator f ((2⁻¹ : ℝ) • z) = 4 * T.indicator f z := by
    intro z
    by_cases hz : z ∈ T
    · have hz2 : 2 * ε ≤ radius z := hz
      have hz' : (2⁻¹ : ℝ) • z ∈ S := by
        show ε ≤ radius ((2⁻¹ : ℝ) • z)
        rw [radius_half]; linarith
      rw [indicator_of_mem hz', indicator_of_mem hz]
      show |kernel ((2⁻¹ : ℝ) • z)| = 4 * |kernel z|
      rw [kernel_half, abs_mul]; norm_num
    · have hz2 : ¬ 2 * ε ≤ radius z := hz
      have hz' : (2⁻¹ : ℝ) • z ∉ S := by
        show ¬ ε ≤ radius ((2⁻¹ : ℝ) • z)
        rw [radius_half]; intro h'; exact hz2 (by linarith)
      rw [indicator_of_notMem hz', indicator_of_notMem hz, mul_zero]
  have e1 : ∫ z, S.indicator f ((2⁻¹ : ℝ) • z) = 4 * ∫ z, S.indicator f z := by
    rw [Measure.integral_comp_smul]
    have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    rw [hfr, smul_eq_mul]
    norm_num
  have e2 : ∫ z, S.indicator f ((2⁻¹ : ℝ) • z) = 4 * ∫ z, T.indicator f z := by
    simp only [key]
    exact integral_const_mul _ _
  have e3 : ∫ z in T, f z = ∫ z in S, f z := by
    rw [← integral_indicator hTm, ← integral_indicator hSm]; linarith
  have e4 : ∫ z in S \ T, f z = 0 := by
    rw [setIntegral_sdiff hTm hfS hTS, e3, sub_self]
  have e5 : f =ᵐ[volume.restrict (S \ T)] 0 := by
    refine (setIntegral_eq_zero_iff_of_nonneg_ae ?_ (hfS.mono_set diff_subset)).1 e4
    exact Filter.Eventually.of_forall (fun z => abs_nonneg _)
  have e6 : ∀ᵐ z, z ∈ S \ T → f z = 0 := (ae_restrict_iff' (hSm.diff hTm)).1 e5
  set U : Set (ℝ × ℝ) := {z | ε < radius z ∧ radius z < 2 * ε ∧ 0 < z.1} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_radius).inter
      ((isOpen_lt continuous_radius continuous_const).inter
        (isOpen_lt continuous_const continuous_fst))
  have hUne : U.Nonempty := by
    refine ⟨(3 / 2 * ε, 0), ?_⟩
    have hr : radius (3 / 2 * ε, 0) = 3 / 2 * ε := by
      unfold radius
      simp only
      rw [show (3 / 2 * ε) ^ 2 + (0 : ℝ) ^ 2 = (3 / 2 * ε) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    show ε < radius (3 / 2 * ε, 0) ∧ radius (3 / 2 * ε, 0) < 2 * ε ∧ 0 < 3 / 2 * ε
    rw [hr]
    refine ⟨by linarith, by linarith, by positivity⟩
  have hUpos : 0 < volume U := hUo.measure_pos volume hUne
  have hUsub : U ⊆ {z | ¬ (z ∈ S \ T → f z = 0)} := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hz
    intro hcontra
    have hmem : z ∈ S \ T := by
      refine ⟨le_of_lt h1, fun hT' => ?_⟩
      have : 2 * ε ≤ radius z := hT'
      linarith
    have h0 : |kernel z| = 0 := hcontra hmem
    have hr : 0 < radius z := lt_trans hε h1
    have hk : 0 < kernel z := by unfold kernel; positivity
    rw [abs_eq_zero] at h0
    linarith
  have hU0 : volume U = 0 := measure_mono_null hUsub (ae_iff.1 e6)
  exact hUpos.ne' hU0

end OMA419894

theorem OMA.solution : type_of% @OMA.S_mo_419894.main := by
  intro ε hε
  exact ⟨fun R => OMA419894.part1 ε hε R, OMA419894.part2 ε hε⟩
