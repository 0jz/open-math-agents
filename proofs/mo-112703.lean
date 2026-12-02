import OMAStatements.S_mo_112703

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace OMA.S_mo_112703

lemma tailAux {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (expMeasure r).real (Set.Ioi t) = Real.exp (-(r * t)) := by
  letI := isProbabilityMeasure_expMeasure hr
  have hc := cdf_expMeasure_eq hr t
  rw [cdf_eq_real, if_pos ht] at hc
  have h := probReal_add_probReal_compl (μ := expMeasure r) (measurableSet_Iic (a := t))
  rw [Set.compl_Iic, hc] at h
  linarith

lemma mixAux {N : ℕ} (hN : 0 < N) (rates : Fin N → ℝ) (hr : ∀ i, 0 < rates i) :
    IsProbabilityMeasure (oneCallLaw rates) := by
  constructor
  rw [oneCallLaw, Measure.smul_apply, Measure.finsetSum_apply]
  have h (i : Fin N) : expMeasure (rates i) Set.univ = 1 := by
    letI := isProbabilityMeasure_expMeasure (hr i)
    exact measure_univ
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, smul_eq_mul, one_div]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (by simp)

lemma tailMixAux {N : ℕ} (rates : Fin N → ℝ) (hr : ∀ i, 0 < rates i)
    {t : ℝ} (ht : 0 ≤ t) :
    (oneCallLaw rates).real (Set.Ioi t) = (∑ i, Real.exp (-(rates i * t))) / (N : ℝ) := by
  have hf (i : Fin N) : expMeasure (rates i) (Set.Ioi t) ≠ ⊤ := by
    letI := isProbabilityMeasure_expMeasure (hr i)
    exact measure_ne_top _ _
  have htail (i : Fin N) : (expMeasure (rates i) (Set.Ioi t)).toReal =
      Real.exp (-(rates i * t)) := tailAux (hr i) ht
  unfold Measure.real
  rw [oneCallLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_sum (fun i _ => hf i)]
  simp_rw [htail]
  rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv, mul_comm]

noncomputable def tallyAux {m : ℕ} (t : ℝ) (x : Fin m → ℝ) : ℝ :=
  ∑ i, (Set.Ioi t).indicator (fun _ : ℝ => (1 : ℝ)) (x i)

lemma tallyMeasAux {m : ℕ} (t : ℝ) : Measurable (tallyAux (m := m) t) := by
  unfold tallyAux
  exact Finset.measurable_sum _ (fun i _ =>
    (measurable_const.indicator measurableSet_Ioi).comp (measurable_pi_apply i))

lemma momAux {m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (s t : ℝ) :
    Integrable (fun x : Fin m → ℝ => Real.exp (s * tallyAux t x))
      (Measure.pi (fun _ : Fin m => μ)) ∧
    mgf (tallyAux (m := m) t) (Measure.pi (fun _ : Fin m => μ)) s =
      (1 + μ.real (Set.Ioi t) * (Real.exp s - 1)) ^ m := by
  let f : ℝ → ℝ := fun x => 1 + (Set.Ioi t).indicator (fun _ => Real.exp s - 1) x
  have hf₁ : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const _
  have hf₂ : Integrable ((Set.Ioi t).indicator (fun _ => Real.exp s - 1)) μ :=
    (integrable_const _).indicator measurableSet_Ioi
  have hf : Integrable f μ := hf₁.add hf₂
  have hprod (x : Fin m → ℝ) : Real.exp (s * tallyAux t x) = ∏ i, f (x i) := by
    unfold tallyAux
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : x i ∈ Set.Ioi t <;> simp [f, hi]
  refine ⟨?_, ?_⟩
  · simp_rw [hprod]
    exact Integrable.fintype_prod (fun _ : Fin m => hf)
  · unfold mgf
    simp_rw [hprod]
    rw [integral_fintype_prod_eq_pow, Fintype.card_fin]
    have hi : (∫ x, f x ∂μ) = 1 + μ.real (Set.Ioi t) * (Real.exp s - 1) := by
      change (∫ x, (1 : ℝ) + (Set.Ioi t).indicator (fun _ => Real.exp s - 1) x ∂μ) = _
      rw [integral_add hf₁ hf₂, integral_indicator measurableSet_Ioi, setIntegral_const,
        integral_const, probReal_univ, one_smul, smul_eq_mul]
    rw [hi]

lemma expPosAux : Real.exp (1 / 4) - 1 ≤ 5 / 16 := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := 1 / 8) (by norm_num) (by norm_num)
  have hh := mul_le_mul h h (Real.exp_nonneg _) (by norm_num)
  rw [← Real.exp_add] at hh
  norm_num at hh ⊢
  linarith

lemma expNegAux : Real.exp (-(1 / 4)) - 1 ≤ -(7 / 32) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 1 / 4) (by norm_num)
  have hh : Real.exp (-(1 / 4)) ≤ 25 / 32 := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    norm_num at h ⊢
    linarith
  linarith

lemma calcAux (m : ℕ) (p a s : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : a * (Real.exp s - 1) ≤ s * (3 * p / 4) - p / 32) :
    Real.exp (-s * (3 * (m : ℝ) * p / 4)) * (1 + a * (Real.exp s - 1)) ^ m ≤
      Real.exp (-(m : ℝ) * p / 32) := by
  have hb : 0 ≤ 1 + a * (Real.exp s - 1) := by
    have he := mul_nonneg ha (Real.exp_nonneg s)
    linarith
  have hc : 1 + a * (Real.exp s - 1) ≤ Real.exp (s * (3 * p / 4) - p / 32) := by
    calc
      _ ≤ 1 + (s * (3 * p / 4) - p / 32) := by linarith only [h]
      _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (s * (3 * p / 4) - p / 32)
  calc
    _ ≤ Real.exp (-s * (3 * (m : ℝ) * p / 4)) * Real.exp (s * (3 * p / 4) - p / 32) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hc _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

lemma errorsAux (m : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (t p : ℝ) :
    let ν := Measure.pi (fun _ : Fin m => μ)
    let A := {x : Fin m → ℝ | 3 * (m : ℝ) * p / 4 ≤ tallyAux t x}
    ((μ.real (Set.Ioi t) ≤ p / 2) → ν.real A ≤ Real.exp (-(m : ℝ) * p / 32)) ∧
    ((p ≤ μ.real (Set.Ioi t)) → ν.real Aᶜ ≤ Real.exp (-(m : ℝ) * p / 32)) := by
  dsimp only
  let a := μ.real (Set.Ioi t)
  have ha : 0 ≤ a := measureReal_nonneg
  have ha' : a ≤ 1 := measureReal_le_one
  constructor
  · intro hu
    obtain ⟨hI, hM⟩ := momAux (m := m) μ (1 / 4) t
    have h := measure_ge_le_exp_mul_mgf (3 * (m : ℝ) * p / 4) (by norm_num) hI
    rw [hM] at h
    refine h.trans (calcAux m p a (1 / 4) ha ha' ?_)
    calc
      _ ≤ a * (5 / 16) := mul_le_mul_of_nonneg_left expPosAux ha
      _ ≤ (p / 2) * (5 / 16) := mul_le_mul_of_nonneg_right hu (by norm_num)
      _ = _ := by ring
  · intro hl
    obtain ⟨hI, hM⟩ := momAux (m := m) μ (-(1 / 4)) t
    have h := measure_le_le_exp_mul_mgf (3 * (m : ℝ) * p / 4) (by norm_num) hI
    rw [hM] at h
    have hs : {x : Fin m → ℝ | 3 * (m : ℝ) * p / 4 ≤ tallyAux t x}ᶜ ⊆
        {x | tallyAux t x ≤ 3 * (m : ℝ) * p / 4} := by
      intro x hx
      change ¬ (3 * (m : ℝ) * p / 4 ≤ tallyAux t x) at hx
      change tallyAux t x ≤ 3 * (m : ℝ) * p / 4
      exact (lt_of_not_ge hx).le
    refine (measureReal_mono hs).trans (h.trans (calcAux m p a (-(1 / 4)) ha ha' ?_))
    calc
      _ ≤ a * (-(7 / 32)) := mul_le_mul_of_nonneg_left expNegAux ha
      _ ≤ p * (-(7 / 32)) := mul_le_mul_of_nonpos_right hl (by norm_num)
      _ = _ := by ring

end OMA.S_mo_112703

open OMA.S_mo_112703

theorem OMA.solution : type_of% @OMA.S_mo_112703.main := by
  intro N hN _ q w δ hq hw hw' hδ _ t p m
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hgap : 0 < 1 / w - 1 := sub_pos.mpr ((lt_div_iff₀ hw).mpr (by linarith))
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by linarith)) (mul_pos hq hgap).le
  have hp : 0 < p := div_pos (Real.exp_pos _) hNr
  have hscale : (q / w - q) * t = Real.log (2 * (N : ℝ)) := by
    rw [show q / w - q = q * (1 / w - 1) by ring]
    dsimp [t]
    exact mul_div_cancel₀ _ (mul_pos hq hgap).ne'
  have hfast : Real.exp (-(q / w * t)) = p / 2 := by
    have he : -(q / w * t) = -(q * t) - Real.log (2 * (N : ℝ)) := by linarith only [hscale]
    rw [he, Real.exp_sub, Real.exp_log (by positivity : 0 < 2 * (N : ℝ))]
    dsimp [p]
    ring
  have hcount : 32 * Real.log (1 / δ) / p ≤ (m : ℝ) := Nat.le_ceil _
  have hfinal : Real.exp (-(m : ℝ) * p / 32) ≤ δ := by
    have hc := (div_le_iff₀ hp).mp hcount
    rw [one_div, Real.log_inv] at hc
    rw [← Real.exp_log hδ]
    exact Real.exp_le_exp.mpr (by linarith only [hc])
  let A : Set (Fin m → ℝ) := {x | 3 * (m : ℝ) * p / 4 ≤ tallyAux t x}
  refine ⟨A, measurableSet_le measurable_const (tallyMeasAux t), ?_⟩
  intro rates hr hsep
  let μ := oneCallLaw rates
  letI : IsProbabilityMeasure μ := mixAux hN rates hr
  let ν := Measure.pi (fun _ : Fin m => μ)
  have hb (S : Set (Fin m → ℝ)) (h : ν.real S ≤ Real.exp (-(m : ℝ) * p / 32)) :
      ν S ≤ ENNReal.ofReal δ := by
    rw [← ofReal_measureReal (measure_ne_top ν S)]
    exact ENNReal.ofReal_le_ofReal (h.trans hfinal)
  obtain ⟨hu, hl⟩ := errorsAux m μ t p
  constructor
  · intro hnone
    apply hb A (hu ?_)
    rw [show μ = oneCallLaw rates from rfl, tailMixAux rates hr ht, div_le_iff₀ hNr]
    calc
      _ ≤ ∑ _ : Fin N, p / 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← hfast, Real.exp_le_exp]
        have hri : q / w ≤ rates i := (div_le_iff₀ hw).mpr (by simpa [mul_comm] using hsep i (hnone i))
        linarith only [mul_le_mul_of_nonneg_right hri ht]
      _ = _ := by simp [mul_comm]
  · rintro ⟨i, hi⟩
    apply hb Aᶜ (hl ?_)
    rw [show μ = oneCallLaw rates from rfl, tailMixAux rates hr ht, le_div_iff₀ hNr]
    calc
      p * (N : ℝ) = Real.exp (-(q * t)) := div_mul_cancel₀ _ hNr.ne'
      _ = Real.exp (-(rates i * t)) := by rw [hi]
      _ ≤ _ := Finset.single_le_sum (fun j _ => Real.exp_nonneg (-(rates j * t))) (Finset.mem_univ i)