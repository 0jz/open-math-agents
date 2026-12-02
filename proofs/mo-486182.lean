import OMAStatements.S_mo_486182
import Mathlib

noncomputable def W291theta : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 2

lemma W291softmax_eq (n : ℕ) (x : Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) :
    OMA.S_mo_486182.softmaxSq W291theta x =
      (Real.exp (x 0 0 * 2 * x 0 0) * x 0 0 /
        ∑ i : Fin (n + 1), Real.exp (x 0 0 * 2 * x i 0)) ^ 2 := by
  simp [OMA.S_mo_486182.softmaxSq, W291theta]

lemma W291softmax_le (n : ℕ) (x : Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) :
    0 ≤ OMA.S_mo_486182.softmaxSq W291theta x ∧
      OMA.S_mo_486182.softmaxSq W291theta x ≤ (x 0 0) ^ 2 := by
  rw [W291softmax_eq]
  refine ⟨sq_nonneg _, ?_⟩
  set w0 := Real.exp (x 0 0 * 2 * x 0 0)
  set D := ∑ i : Fin (n + 1), Real.exp (x 0 0 * 2 * x i 0) with hDdef
  have hw0 : 0 < w0 := Real.exp_pos _
  have hD : w0 ≤ D := by
    rw [hDdef, Fin.sum_univ_succ]
    have : 0 ≤ ∑ i : Fin n, Real.exp (x 0 0 * 2 * x i.succ 0) :=
      Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)
    linarith
  have hDp : 0 < D := lt_of_lt_of_le hw0 hD
  have hr : w0 / D ≤ 1 := by rw [div_le_one hDp]; exact hD
  have hr0 : 0 ≤ w0 / D := by positivity
  have : w0 * x 0 0 / D = (w0 / D) * x 0 0 := by ring
  rw [this, mul_pow]
  have : (w0 / D) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (x 0 0)]

lemma W291softmax_ge (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hn : (n : ℝ) ≤ Real.exp (s ^ 2 / 2))
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) (h0 : s ≤ x 0 0)
    (hi : ∀ i : Fin n, x i.succ 0 ≤ 3 * s / 4) :
    s ^ 2 / 4 ≤ OMA.S_mo_486182.softmaxSq W291theta x := by
  rw [W291softmax_eq]
  set u := x 0 0 with hu
  set w0 := Real.exp (u * 2 * u)
  set D := ∑ i : Fin (n + 1), Real.exp (u * 2 * x i 0) with hDdef
  have hw0 : 0 < w0 := Real.exp_pos _
  have hu0 : 0 ≤ u := le_trans hs h0
  have hrest : ∑ i : Fin n, Real.exp (u * 2 * x i.succ 0) ≤ n * Real.exp (u * 2 * (3 * s / 4)) := by
    have : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Real.exp (u * 2 * x i.succ 0) ≤ Real.exp (u * 2 * (3 * s / 4)) := by
      intro i _
      apply Real.exp_le_exp.2
      have := hi i
      nlinarith
    calc _ ≤ ∑ _i : Fin n, Real.exp (u * 2 * (3 * s / 4)) := Finset.sum_le_sum this
      _ = n * Real.exp (u * 2 * (3 * s / 4)) := by simp
  have hbig : (n : ℝ) * Real.exp (u * 2 * (3 * s / 4)) ≤ w0 := by
    calc (n : ℝ) * Real.exp (u * 2 * (3 * s / 4))
        ≤ Real.exp (s ^ 2 / 2) * Real.exp (u * 2 * (3 * s / 4)) :=
          mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
      _ = Real.exp (s ^ 2 / 2 + u * 2 * (3 * s / 4)) := (Real.exp_add _ _).symm
      _ ≤ w0 := by
          apply Real.exp_le_exp.2
          nlinarith
  have hD1 : D ≤ 2 * w0 := by
    have : D = w0 + ∑ i : Fin n, Real.exp (u * 2 * x i.succ 0) := by
      rw [hDdef, Fin.sum_univ_succ]
    linarith
  have hD0 : w0 ≤ D := by
    have : D = w0 + ∑ i : Fin n, Real.exp (u * 2 * x i.succ 0) := by
      rw [hDdef, Fin.sum_univ_succ]
    have : 0 ≤ ∑ i : Fin n, Real.exp (u * 2 * x i.succ 0) :=
      Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)
    linarith
  have hDp : 0 < D := lt_of_lt_of_le hw0 hD0
  have hq : u / 2 ≤ w0 * u / D := by
    rw [le_div_iff₀ hDp]
    nlinarith
  have hs2 : s / 2 ≤ w0 * u / D := by linarith
  nlinarith

open MeasureTheory ProbabilityTheory in
lemma W291tail (a : ℝ) (ha : 0 ≤ a) :
    (gaussianReal 0 1).real {x | a ≤ x} ≤ Real.exp (-(a ^ 2 / 2)) := by
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (t := a) a ha
    (by simpa using (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) a))
  rw [mgf_id_gaussianReal] at h
  simp only [id] at h
  rw [← Real.exp_add] at h
  convert h using 2
  push_cast
  ring

open MeasureTheory ProbabilityTheory in
lemma W291interval (s : ℝ) (hs : 0 ≤ s) :
    Real.exp (-((s + 1) ^ 2 / 2)) / 3 ≤ (gaussianReal 0 1).real (Set.Icc s (s + 1)) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      (fun x _ => gaussianPDFReal_nonneg 0 1 x))]
  have hpi : Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    push_cast
    nlinarith [Real.pi_lt_d2]
  have hpos : 0 < Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)) := by
    apply Real.sqrt_pos.2; push_cast; positivity
  have key : ∀ x ∈ Set.Icc s (s + 1), Real.exp (-((s + 1) ^ 2 / 2)) / 3 ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    rw [gaussianPDFReal]
    have h1 : Real.exp (-((s + 1) ^ 2 / 2)) ≤ Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) := by
      apply Real.exp_le_exp.2
      push_cast
      have := hx.1; have := hx.2
      nlinarith
    rw [inv_mul_eq_div]
    rw [div_le_div_iff₀ (by norm_num) hpos]
    nlinarith [Real.exp_pos (-((s + 1) ^ 2 / 2))]
  have := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Icc
    (by simp) key (integrable_gaussianPDFReal 0 1).integrableOn
  simp at this
  linarith

open MeasureTheory ProbabilityTheory in
lemma W291mp :
    MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 1) => y 0)
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) (gaussianReal 0 1) := by
  have := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
    (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosSemidef.one (i := 0)
  simpa using this

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_486182.main := by
  intro h
  obtain ⟨C, hC⟩ := h 1 one_pos 1 W291theta Matrix.PosDef.one
  set s : ℝ := 96 * |C| + 33 with hsdef
  have hCa := abs_nonneg C
  have hs : 33 ≤ s := by linarith
  set n : ℕ := ⌊Real.exp (9 * s ^ 2 / 32) / 2⌋₊ with hndef
  have hn1 : (n : ℝ) ≤ Real.exp (9 * s ^ 2 / 32) / 2 :=
    Nat.floor_le (by positivity)
  have hn2 : Real.exp (9 * s ^ 2 / 32) / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn3 : (n : ℝ) ≤ Real.exp (s ^ 2 / 2) := by
    have : Real.exp (9 * s ^ 2 / 32) ≤ Real.exp (s ^ 2 / 2) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith [Real.exp_pos (9 * s ^ 2 / 32)]
  have hI := hC n
  set μ1 := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  set P := Measure.pi (fun _ : Fin (n + 1) => μ1)
  set A : Set (EuclideanSpace ℝ (Fin 1)) := (fun y => y 0) ⁻¹' Set.Icc s (s + 1)
  set B : Set (EuclideanSpace ℝ (Fin 1)) := (fun y => y 0) ⁻¹' Set.Iic (3 * s / 4)
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin 1) => y 0) := W291mp.measurable
  have hA : MeasurableSet A := hmeas measurableSet_Icc
  have hB : MeasurableSet B := hmeas measurableSet_Iic
  set E : Set (Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) :=
    Set.univ.pi (fun i => if i = 0 then A else B)
  have hE : MeasurableSet E :=
    MeasurableSet.univ_pi (fun i => by split_ifs; exacts [hA, hB])
  -- measure of E
  have hμA : μ1.real A = (gaussianReal 0 1).real (Set.Icc s (s + 1)) := by
    rw [measureReal_def, measureReal_def, W291mp.measure_preimage measurableSet_Icc.nullMeasurableSet]
  have hμB : μ1.real B = (gaussianReal 0 1).real (Set.Iic (3 * s / 4)) := by
    rw [measureReal_def, measureReal_def, W291mp.measure_preimage measurableSet_Iic.nullMeasurableSet]
  have hPE : P.real E = μ1.real A * μ1.real B ^ n := by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_succ]
    simp [measureReal_def, Fin.succ_ne_zero]
  have hB1 : 1 - Real.exp (-((3 * s / 4) ^ 2 / 2)) ≤ μ1.real B := by
    rw [hμB]
    have h1 := W291tail (3 * s / 4) (by linarith)
    have h2 : (gaussianReal 0 1).real (Set.Iic (3 * s / 4)) +
        (gaussianReal 0 1).real (Set.Ioi (3 * s / 4)) = 1 := by
      rw [← Set.compl_Iic, measureReal_add_measureReal_compl measurableSet_Iic]
      simp
    have h3 : (gaussianReal 0 1).real (Set.Ioi (3 * s / 4)) ≤
        (gaussianReal 0 1).real {x | 3 * s / 4 ≤ x} :=
      measureReal_mono (fun x hx => by simp only [Set.mem_Ioi] at hx; exact (le_of_lt hx : 3 * s / 4 ≤ x))
    linarith
  have hexp : Real.exp (-((3 * s / 4) ^ 2 / 2)) * Real.exp (9 * s ^ 2 / 32) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have hBn : 1 / 2 ≤ μ1.real B ^ n := by
    have hb := one_add_mul_le_pow (a := -Real.exp (-((3 * s / 4) ^ 2 / 2)))
      (by have := Real.exp_le_one_iff.2 (by nlinarith : -((3 * s / 4) ^ 2 / 2) ≤ 0); linarith) n
    have hpe := Real.exp_pos (-((3 * s / 4) ^ 2 / 2))
    have : (n : ℝ) * Real.exp (-((3 * s / 4) ^ 2 / 2)) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hn1 hpe.le
      nlinarith
    have hle1 : Real.exp (-((3 * s / 4) ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    have hmono : (1 + -Real.exp (-((3 * s / 4) ^ 2 / 2))) ^ n ≤ μ1.real B ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith) n
    nlinarith
  have hAl := W291interval s (by linarith)
  have hPE2 : Real.exp (-((s + 1) ^ 2 / 2)) / 6 ≤ P.real E := by
    rw [hPE, ← hμA] at *
    have : 0 ≤ Real.exp (-((s + 1) ^ 2 / 2)) / 3 := by positivity
    rw [hPE]
    nlinarith
  -- integrability
  have hmp0 : MeasurePreserving (fun x : Fin (n + 1) → EuclideanSpace ℝ (Fin 1) => x 0 0) P
      (gaussianReal 0 1) :=
    W291mp.comp (measurePreserving_eval (fun _ : Fin (n + 1) => μ1) 0)
  have hsqint : Integrable (fun x : Fin (n + 1) → EuclideanSpace ℝ (Fin 1) => (x 0 0) ^ 2) P := by
    have : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    exact hmp0.integrable_comp_of_integrable this
  have hFmeas : Measurable (fun x : Fin (n + 1) → EuclideanSpace ℝ (Fin 1) =>
      OMA.S_mo_486182.softmaxSq W291theta x) := by
    unfold OMA.S_mo_486182.softmaxSq
    fun_prop
  have hFint : Integrable (fun x : Fin (n + 1) → EuclideanSpace ℝ (Fin 1) =>
      OMA.S_mo_486182.softmaxSq W291theta x) P := by
    refine hsqint.mono' hFmeas.aestronglyMeasurable (ae_of_all _ (fun x => ?_))
    have := W291softmax_le n x
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  have hlow : (s ^ 2 / 4) * P.real E ≤
      ∫ x, OMA.S_mo_486182.softmaxSq (n := n) W291theta x ∂P := by
    have h1 : ∫ x, E.indicator (fun _ => s ^ 2 / 4) x ∂P = P.real E • (s ^ 2 / 4) :=
      integral_indicator_const _ hE
    rw [smul_eq_mul] at h1
    rw [mul_comm, ← h1]
    apply integral_mono ((integrable_const _).indicator hE) hFint
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      have hx' := Set.mem_univ_pi.1 hx
      apply W291softmax_ge n s (by linarith) hn3 x
      · have := hx' 0; simp [A] at this; exact this.1
      · intro i
        have := hx' i.succ
        simp [B, Fin.succ_ne_zero] at this
        exact this
    · rw [Set.indicator_of_notMem hx]
      exact (W291softmax_le n x).1
  have hI' : ∫ x, OMA.S_mo_486182.softmaxSq (n := n) W291theta x ∂P ≤ C / ((n : ℝ) + 1) ^ 2 := hI
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfin : (s ^ 2 / 4) * (Real.exp (-((s + 1) ^ 2 / 2)) / 6) ≤ C / ((n : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hPE2 (by positivity : (0:ℝ) ≤ s ^ 2 / 4)
    linarith
  rw [le_div_iff₀ (by positivity)] at hfin
  have hsq : Real.exp (9 * s ^ 2 / 16) / 4 ≤ ((n : ℝ) + 1) ^ 2 := by
    have h2 : (Real.exp (9 * s ^ 2 / 32) / 2) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hn2.le 2
    have : (Real.exp (9 * s ^ 2 / 32) / 2) ^ 2 = Real.exp (9 * s ^ 2 / 16) / 4 := by
      rw [div_pow, ← Real.exp_nat_mul]; ring_nf
    linarith
  have hexp2 : Real.exp (-((s + 1) ^ 2 / 2)) * Real.exp (9 * s ^ 2 / 16) ≥ 1 := by
    rw [← Real.exp_add]
    apply Real.one_le_exp
    nlinarith
  have hpos1 : 0 ≤ s ^ 2 / 4 * (Real.exp (-((s + 1) ^ 2 / 2)) / 6) := by positivity
  have : s ^ 2 / 96 ≤ s ^ 2 / 4 * (Real.exp (-((s + 1) ^ 2 / 2)) / 6) * ((n : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq hpos1
    nlinarith [sq_nonneg s]
  have hCle : C ≤ |C| := le_abs_self C
  nlinarith
