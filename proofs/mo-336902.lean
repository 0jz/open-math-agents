import OMAStatements.S_mo_336902

open MeasureTheory ProbabilityTheory
open scoped BigOperators

lemma OMA.small_log_gaussian (m : ℝ) (v : NNReal) (hv : 0 < v)
    (hc : 2 * Real.pi * (v : ℝ) = (1 / 4 : ℝ)^2) :
    0 < ∫ x : ℝ, Real.log (gaussianPDFReal m v x) ∂(gaussianReal m v) := by
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hvar := variance_eq_integral (μ := gaussianReal m v) (X := id) measurable_id.aemeasurable
  have hmoment : (∫ x : ℝ, (x - m)^2 ∂(gaussianReal m v)) = (v : ℝ) := by
    simpa only [variance_id_gaussianReal, integral_id_gaussianReal, id_eq] using hvar.symm
  have hi : Integrable (fun x : ℝ => (x - m)^2) (gaussianReal m v) := by
    by_contra hn
    rw [integral_undef hn] at hmoment
    exact (ne_of_gt hvR) hmoment.symm
  have hlog (x : ℝ) : Real.log (gaussianPDFReal m v x) =
      Real.log 4 + (-(2 * (v : ℝ))⁻¹) * (x - m)^2 := by
    rw [gaussianPDFReal_def, hc, Real.sqrt_sq (by norm_num : 0 ≤ (1 / 4 : ℝ))]
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
    norm_num [div_eq_mul_inv]
    ring
  simp_rw [hlog]
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul, hmoment]
  simp only [integral_const, probReal_univ, one_smul]
  have he : (-(2 * (v : ℝ))⁻¹) * (v : ℝ) = -(1 / 2) := by
    field_simp [ne_of_gt hvR]
  rw [he]
  have hb := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (4 : ℝ))
  norm_num at hb
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336902.main) := by
  intro h
  let v : NNReal := ⟨1 / (32 * Real.pi), by positivity⟩
  have hvR : 0 < (v : ℝ) := by
    change 0 < (1 / (32 * Real.pi) : ℝ)
    positivity
  have hv : 0 < v := by exact_mod_cast hvR
  have hc : 2 * Real.pi * (v : ℝ) = (1 / 4 : ℝ)^2 := by
    change 2 * Real.pi * (1 / (32 * Real.pi)) = (1 / 4 : ℝ)^2
    field_simp [Real.pi_ne_zero]
    <;> ring
  let g : Fin 2 → ℝ := fun i => (i.val : ℝ)
  have hg : Function.Injective g := by
    intro i j hij
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at hij
    exact_mod_cast hij
  have hh := h 2 (by decide) g hg v hv
  dsimp only [OMA.S_mo_336902.conditionalEntropy] at hh
  let j : Fin 2 → ℝ → ℝ := fun i x => gaussianPDFReal (g i) v x / (2 : ℝ)
  change 0 < -((∑ i : Fin 2, ∫ x, Real.log (gaussianPDFReal (g i) v x) ∂(gaussianReal (g i) v)) / 2) -
    -((∑ i : Fin 2, ∫ x, Real.log (j i x / ∑ k : Fin 2, j k x) ∂(gaussianReal (g i) v)) / 2) at hh
  have hj (i : Fin 2) (x : ℝ) : 0 < j i x :=
    div_pos (gaussianPDFReal_pos _ _ _ (ne_of_gt hv)) (by norm_num)
  have hp (i : Fin 2) :
      (∫ x, Real.log (j i x / ∑ k : Fin 2, j k x) ∂(gaussianReal (g i) v)) ≤ 0 := by
    apply integral_nonpos
    intro x
    have hle : j i x ≤ ∑ k : Fin 2, j k x :=
      Finset.single_le_sum (fun k _ => (hj k x).le) (Finset.mem_univ i)
    have hm := (hj i x).trans_le hle
    exact Real.log_nonpos (div_nonneg (hj i x).le hm.le) ((div_le_one hm).2 hle)
  have hp' := Finset.sum_nonpos (s := (Finset.univ : Finset (Fin 2))) (fun i _ => hp i)
  have hg' := Finset.sum_pos (s := (Finset.univ : Finset (Fin 2)))
    (fun i _ => OMA.small_log_gaussian (g i) v hv hc) Finset.univ_nonempty
  linarith
