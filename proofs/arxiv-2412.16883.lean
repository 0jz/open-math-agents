import OMAStatements.S_arxiv_2412_16883
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.S_arxiv_2412_16883

lemma exp_lip_aux (u v : ℝ) (huv : u ≤ v) :
    Real.exp (-(u ^ 2) / 4) - Real.exp (-(v ^ 2) / 4) ≤ v - u := by
  have hE0 : 0 < Real.exp (-(u ^ 2) / 4) := Real.exp_pos _
  have hF0 : 0 < Real.exp (-(v ^ 2) / 4) := Real.exp_pos _
  have hE1 : Real.exp (-(u ^ 2) / 4) * (1 + u ^ 2 / 4) ≤ 1 := by
    have h1 : 1 + u ^ 2 / 4 ≤ Real.exp (u ^ 2 / 4) := by
      have := Real.add_one_le_exp (u ^ 2 / 4)
      linarith
    have h2 : Real.exp (-(u ^ 2) / 4) * Real.exp (u ^ 2 / 4) = 1 := by
      rw [← Real.exp_add]
      have : -(u ^ 2) / 4 + u ^ 2 / 4 = 0 := by ring
      rw [this, Real.exp_zero]
    have h3 := mul_le_mul_of_nonneg_left h1 hE0.le
    linarith
  have hEle : Real.exp (-(u ^ 2) / 4) ≤ 1 := by
    have : 0 ≤ Real.exp (-(u ^ 2) / 4) * (u ^ 2 / 4) := by positivity
    linarith
  have hF : Real.exp (-(v ^ 2) / 4)
      = Real.exp (-(u ^ 2) / 4) * Real.exp (-(v ^ 2 - u ^ 2) / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hx : 1 - (v ^ 2 - u ^ 2) / 4 ≤ Real.exp (-(v ^ 2 - u ^ 2) / 4) := by
    have := Real.add_one_le_exp (-(v ^ 2 - u ^ 2) / 4)
    linarith
  by_cases h1 : 1 ≤ v - u
  · linarith
  · have h1 : v - u < 1 := not_le.mp h1
    have h2 : Real.exp (-(u ^ 2) / 4) - Real.exp (-(v ^ 2) / 4)
        ≤ Real.exp (-(u ^ 2) / 4) * ((v ^ 2 - u ^ 2) / 4) := by
      rw [hF]
      have := mul_le_mul_of_nonneg_left hx hE0.le
      linarith
    have h4 : Real.exp (-(u ^ 2) / 4) * (2 * u + 1) ≤ 4 := by
      have : Real.exp (-(u ^ 2) / 4) * (2 * u + 1)
          ≤ Real.exp (-(u ^ 2) / 4) * (4 + u ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u - 1)]) hE0.le
      linarith
    have h5 : (v ^ 2 - u ^ 2) / 4 ≤ (v - u) * (2 * u + 1) / 4 := by
      nlinarith
    have h6 : 0 ≤ v - u := by linarith
    have h7 := mul_le_mul_of_nonneg_left h5 hE0.le
    have h8 := mul_le_mul_of_nonneg_left h4 h6
    have h9 : Real.exp (-(u ^ 2) / 4) * ((v - u) * (2 * u + 1) / 4)
        = (v - u) * (Real.exp (-(u ^ 2) / 4) * (2 * u + 1)) / 4 := by ring
    linarith

lemma exp_lip (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.exp (-(u ^ 2) / 4) - Real.exp (-(v ^ 2) / 4)) ^ 2 ≤ (u - v) ^ 2 := by
  rcases le_total u v with h | h
  · have h1 := exp_lip_aux u v h
    have h2 : Real.exp (-(v ^ 2) / 4) ≤ Real.exp (-(u ^ 2) / 4) :=
      Real.exp_le_exp.mpr (by nlinarith)
    nlinarith
  · have h1 := exp_lip_aux v u h
    have h2 : Real.exp (-(u ^ 2) / 4) ≤ Real.exp (-(v ^ 2) / 4) :=
      Real.exp_le_exp.mpr (by nlinarith)
    nlinarith

lemma integrable_of_bdd {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (φ : X → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ w, |φ w| ≤ C) : Integrable φ μ :=
  Integrable.of_bound hφ.aestronglyMeasurable C
    (Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hC w)

lemma core {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ w, 0 < f w) (hf1 : ∀ w, f w ≤ 1) (hg0 : ∀ w, 0 < g w) (hg1 : ∀ w, g w ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hD : ∫ w, (f w - g w) ^ 2 ∂μ ≤ ε ^ 2)
    (s r : ℝ) (hs : 0 < s) (hr : 0 < r)
    (ha : ∫ w, f w ^ 2 ∂μ = s ^ 2) (hb : ∫ w, g w ^ 2 ∂μ = r ^ 2)
    (hsmall : ε ^ 2 ≤ s ^ 2 / 4) :
    Real.sqrt ((∫ w, (Real.sqrt (f w ^ 2 / s ^ 2) - Real.sqrt (g w ^ 2 / r ^ 2)) ^ 2 ∂μ) / 2)
      ≤ ε / s := by
  have if2 : Integrable (fun w => f w ^ 2) μ :=
    integrable_of_bdd μ _ (hf.pow_const 2) 1 (fun w => by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [hf0 w, hf1 w])
  have ig2 : Integrable (fun w => g w ^ 2) μ :=
    integrable_of_bdd μ _ (hg.pow_const 2) 1 (fun w => by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [hg0 w, hg1 w])
  have ifg : Integrable (fun w => f w * g w) μ :=
    integrable_of_bdd μ _ (hf.mul hg) 1 (fun w => by
      rw [abs_of_nonneg (mul_nonneg (hf0 w).le (hg0 w).le)]
      nlinarith [hf0 w, hf1 w, hg0 w, hg1 w])
  have iD : Integrable (fun w => (f w - g w) ^ 2) μ :=
    integrable_of_bdd μ _ ((hf.sub hg).pow_const 2) 1 (fun w => by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [hf0 w, hf1 w, hg0 w, hg1 w])
  obtain ⟨P, hP⟩ : ∃ P, ∫ w, f w * g w ∂μ = P := ⟨_, rfl⟩
  have hDeq : ∫ w, (f w - g w) ^ 2 ∂μ = s ^ 2 + r ^ 2 - 2 * P := by
    have h1 : (fun w => (f w - g w) ^ 2)
        = fun w => f w ^ 2 + g w ^ 2 - 2 * (f w * g w) := by
      ext w
      ring
    have i1 : Integrable (fun w => f w ^ 2 + g w ^ 2) μ := if2.add ig2
    have i2 : Integrable (fun w => 2 * (f w * g w)) μ := ifg.const_mul 2
    rw [h1, integral_sub i1 i2, integral_add if2 ig2, integral_const_mul, ha, hb, hP]
  have hab : s ^ 2 ≤ 2 * r ^ 2 + 2 * (s ^ 2 + r ^ 2 - 2 * P) := by
    rw [← hDeq, ← ha, ← hb]
    have h1 : ∫ w, f w ^ 2 ∂μ ≤ ∫ w, (2 * g w ^ 2 + 2 * (f w - g w) ^ 2) ∂μ :=
      integral_mono if2 ((ig2.const_mul 2).add (iD.const_mul 2))
        (fun w => by
          show f w ^ 2 ≤ 2 * g w ^ 2 + 2 * (f w - g w) ^ 2
          nlinarith [sq_nonneg (f w - 2 * g w)])
    rw [integral_add (ig2.const_mul 2) (iD.const_mul 2), integral_const_mul,
      integral_const_mul] at h1
    exact h1
  have key : ∫ w, (Real.sqrt (f w ^ 2 / s ^ 2) - Real.sqrt (g w ^ 2 / r ^ 2)) ^ 2 ∂μ
      = 2 - 2 * P / (s * r) := by
    have h1 : (fun w => (Real.sqrt (f w ^ 2 / s ^ 2) - Real.sqrt (g w ^ 2 / r ^ 2)) ^ 2)
        = fun w => (1 / s ^ 2) * f w ^ 2 + (1 / r ^ 2) * g w ^ 2
            - (2 / (s * r)) * (f w * g w) := by
      ext w
      rw [← div_pow, ← div_pow, Real.sqrt_sq (div_nonneg (hf0 w).le hs.le),
        Real.sqrt_sq (div_nonneg (hg0 w).le hr.le)]
      field_simp
      ring
    have j1 : Integrable (fun w => (1 / s ^ 2) * f w ^ 2) μ := if2.const_mul _
    have j2 : Integrable (fun w => (1 / r ^ 2) * g w ^ 2) μ := ig2.const_mul _
    have j3 : Integrable (fun w => (1 / s ^ 2) * f w ^ 2 + (1 / r ^ 2) * g w ^ 2) μ :=
      j1.add j2
    have j4 : Integrable (fun w => (2 / (s * r)) * (f w * g w)) μ := ifg.const_mul _
    rw [h1, integral_sub j3 j4, integral_add j1 j2, integral_const_mul,
      integral_const_mul, integral_const_mul, ha, hb, hP]
    field_simp
    ring
  rw [key]
  rw [Real.sqrt_le_left (div_nonneg hε.le hs.le)]
  have hDle : s ^ 2 + r ^ 2 - 2 * P ≤ ε ^ 2 := by rw [← hDeq]; exact hD
  have hsr : s ≤ 2 * r := by
    by_contra hcon
    have hcon : 2 * r < s := not_le.mp hcon
    nlinarith
  have h1 : s * r - P ≤ ε ^ 2 / 2 := by nlinarith [sq_nonneg (s - r)]
  have h2 : (2 - 2 * P / (s * r)) / 2 = (s * r - P) / (s * r) := by
    field_simp
  rw [h2, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg s),
    mul_nonneg (mul_nonneg (sq_nonneg ε) hs.le) (sub_nonneg.mpr hsr)]

lemma likelihood_eq {X : Type} {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (G : X → EuclideanSpace ℝ (Fin d)) (w : X) :
    likelihood y G w = (Real.exp (-(‖y - G w‖ ^ 2) / 4)) ^ 2 := by
  unfold likelihood
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma sqint_le {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (d : ℕ) (h : X → EuclideanSpace ℝ (Fin d)) (hh : Measurable h) (ε : ℝ) (hε : 0 < ε)
    (hb : eLpNorm h 2 μ ≤ ENNReal.ofReal ε) :
    Integrable (fun w => ‖h w‖ ^ 2) μ ∧ ∫ w, ‖h w‖ ^ 2 ∂μ ≤ ε ^ 2 := by
  have hmem : MemLp h 2 μ :=
    ⟨hh.aestronglyMeasurable, lt_of_le_of_lt hb ENNReal.ofReal_lt_top⟩
  have hint : Integrable (fun w => ‖h w‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hmem
  refine ⟨hint, ?_⟩
  have h1 := hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [h1] at hb
  have h2 := (ENNReal.ofReal_le_ofReal_iff hε.le).mp hb
  have h3 : (fun w => ‖h w‖ ^ (2 : ENNReal).toReal) = fun w => ‖h w‖ ^ 2 := by
    ext w
    simp
  rw [h3] at h2
  have hI0 : 0 ≤ ∫ w, ‖h w‖ ^ 2 ∂μ := integral_nonneg (fun w => by positivity)
  have h4 : (2 : ENNReal).toReal⁻¹ = (1 / 2 : ℝ) := by simp
  rw [h4, ← Real.sqrt_eq_rpow] at h2
  have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  rwa [Real.sq_sqrt hI0] at h5

lemma evidence_pos {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (K : X → EuclideanSpace ℝ (Fin d))
    (hK : Measurable K) : 0 < evidence μ y K := by
  unfold evidence likelihood
  apply integral_exp_pos
  exact integrable_of_bdd μ _
    (Real.measurable_exp.comp ((((measurable_const.sub hK).norm.pow_const 2).neg).div_const 2))
    1 (fun w => by
      show |Real.exp (-(‖y - K w‖ ^ 2) / 2)| ≤ 1
      rw [abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have := sq_nonneg ‖y - K w‖
      linarith)

lemma main_bound {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (G H : X → EuclideanSpace ℝ (Fin d))
    (hG : Measurable G) (hH : Measurable H) (ε : ℝ) (hε : 0 < ε)
    (hb : eLpNorm (H - G) 2 μ ≤ ENNReal.ofReal ε)
    (s : ℝ) (hs : 0 < s) (hsa : evidence μ y G = s ^ 2)
    (hsmall : ε ^ 2 ≤ s ^ 2 / 4) :
    hellinger μ y G H ≤ ε / s := by
  have hmeas : ∀ K : X → EuclideanSpace ℝ (Fin d), Measurable K →
      Measurable (fun w => Real.exp (-(‖y - K w‖ ^ 2) / 4)) := by
    intro K hK
    exact Real.measurable_exp.comp
      ((((measurable_const.sub hK).norm.pow_const 2).neg).div_const 4)
  have hle1 : ∀ K : X → EuclideanSpace ℝ (Fin d), ∀ w,
      Real.exp (-(‖y - K w‖ ^ 2) / 4) ≤ 1 := by
    intro K w
    rw [Real.exp_le_one_iff]
    have := sq_nonneg ‖y - K w‖
    linarith
  have hrpos := evidence_pos μ d y H hH
  obtain ⟨r, hr, hrb⟩ : ∃ r : ℝ, 0 < r ∧ evidence μ y H = r ^ 2 :=
    ⟨Real.sqrt (evidence μ y H), Real.sqrt_pos.mpr hrpos, (Real.sq_sqrt hrpos.le).symm⟩
  have hD := sqint_le μ d (H - G) (hH.sub hG) ε hε hb
  have hDD : ∫ w, (Real.exp (-(‖y - G w‖ ^ 2) / 4)
      - Real.exp (-(‖y - H w‖ ^ 2) / 4)) ^ 2 ∂μ ≤ ε ^ 2 := by
    refine le_trans ?_ hD.2
    refine integral_mono ?_ hD.1 ?_
    · exact integrable_of_bdd μ _ (((hmeas G hG).sub (hmeas H hH)).pow_const 2) 1 (fun w => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 := hle1 G w
        have h2 := hle1 H w
        have h3 := Real.exp_pos (-(‖y - G w‖ ^ 2) / 4)
        have h4 := Real.exp_pos (-(‖y - H w‖ ^ 2) / 4)
        nlinarith)
    · intro w
      show (Real.exp (-(‖y - G w‖ ^ 2) / 4) - Real.exp (-(‖y - H w‖ ^ 2) / 4)) ^ 2
        ≤ ‖(H - G) w‖ ^ 2
      refine le_trans (exp_lip _ _ (norm_nonneg _) (norm_nonneg _)) ?_
      have h1 : |‖y - G w‖ - ‖y - H w‖| ≤ ‖(H - G) w‖ := by
        have h2 := abs_norm_sub_norm_le (y - G w) (y - H w)
        have h3 : y - G w - (y - H w) = (H - G) w := by
          rw [Pi.sub_apply]
          abel
        rwa [h3] at h2
      rw [← sq_abs (‖y - G w‖ - ‖y - H w‖)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hfin := core μ _ _ (hmeas G hG) (hmeas H hH) (fun w => Real.exp_pos _) (hle1 G)
    (fun w => Real.exp_pos _) (hle1 H) ε hε hDD s r hs hr
    (by rw [← hsa]; unfold evidence; simp only [likelihood_eq])
    (by rw [← hrb]; unfold evidence; simp only [likelihood_eq]) hsmall
  unfold hellinger
  simp only [likelihood_eq]
  rw [hsa, hrb]
  exact hfin

end OMA.S_arxiv_2412_16883

open OMA.S_arxiv_2412_16883 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16883.main := by
  intro X _ μ _ d y G Gε hG hGε hb
  have ha : 0 < evidence μ y G := evidence_pos μ d y G hG
  obtain ⟨s, hs0, hsa⟩ : ∃ s : ℝ, 0 < s ∧ evidence μ y G = s ^ 2 :=
    ⟨Real.sqrt (evidence μ y G), Real.sqrt_pos.mpr ha, (Real.sq_sqrt ha.le).symm⟩
  have h1 : Tendsto (fun ε : ℝ => ε / s) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun ε : ℝ => ε / s) (𝓝 0) (𝓝 (0 / s)) :=
      (continuous_id.div_const s).tendsto 0
    rw [zero_div] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun ε => Real.sqrt_nonneg _) ?_ h1
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < s / 2 by positivity)] with ε hε
  refine main_bound μ d y G (Gε ε) hG (hGε ε) ε hε.1 (hb ε hε.1) s hs0 hsa ?_
  have h3 := mul_nonneg (sub_nonneg.mpr hε.2.le) (add_pos (half_pos hs0) hε.1).le
  nlinarith
