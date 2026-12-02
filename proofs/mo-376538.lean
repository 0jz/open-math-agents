import OMAStatements.S_mo_376538
import Mathlib

namespace OMA.S_mo_376538.Aux

open MeasureTheory ProbabilityTheory NNReal

theorem key_ineq_upper (α t μ x : ℝ) (hα : 0 ≤ α) (hb : 0 < α - t) :
    -α * (x - μ) ^ 2 + t * x ^ 2 ≤ -((α - t) / 2) * x ^ 2 + 2 * α ^ 2 * μ ^ 2 / (α - t) := by
  have e : (α - t) * ((-((α - t) / 2) * x ^ 2 + 2 * α ^ 2 * μ ^ 2 / (α - t)) -
      (-α * (x - μ) ^ 2 + t * x ^ 2)) =
      ((α - t) * x - 2 * α * μ) ^ 2 / 2 + α * μ ^ 2 * (α - t) := by
    field_simp
    ring
  have h2 : 0 ≤ (α - t) * ((-((α - t) / 2) * x ^ 2 + 2 * α ^ 2 * μ ^ 2 / (α - t)) -
      (-α * (x - μ) ^ 2 + t * x ^ 2)) := by
    rw [e]; positivity
  linarith [(mul_nonneg_iff_of_pos_left hb).1 h2]

theorem gauss1 (μ : ℝ) (v : ℝ≥0) (t : ℝ) (ht : 0 < t) :
    Integrable (fun x => Real.exp (t * x ^ 2)) (gaussianReal μ v) ↔ 2 * t * v < 1 := by
  by_cases hv : v = 0
  · subst hv
    simp only [gaussianReal_zero_var, NNReal.coe_zero, mul_zero, zero_lt_one, iff_true]
    exact integrable_dirac enorm_lt_top
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF μ v) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal]
  have hw : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (NNReal.coe_eq_zero.1 h.symm))
  have hc : (0 : ℝ) < (√(2 * Real.pi * v))⁻¹ := by positivity
  set α : ℝ := 1 / (2 * v) with hα
  have hαpos : 0 < α := by positivity
  have hexp : ∀ x : ℝ, (√(2 * Real.pi * v))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * v)) *
      Real.exp (t * x ^ 2) = (√(2 * Real.pi * v))⁻¹ * Real.exp (-α * (x - μ) ^ 2 + t * x ^ 2) := by
    intro x
    rw [mul_assoc, ← Real.exp_add]
    congr 3
    rw [hα]; ring
  simp_rw [hexp]
  rw [integrable_const_mul_iff (IsUnit.mk0 _ hc.ne')]
  have hiff : 2 * t * v < 1 ↔ 0 < α - t := by
    rw [hα, sub_pos, lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [hiff]
  constructor
  · intro h
    by_contra hle
    rw [not_lt] at hle
    have hlow : ∀ x, 0 ≤ μ * x → Real.exp (-t * μ ^ 2) ≤ Real.exp (-α * (x - μ) ^ 2 + t * x ^ 2) := by
      intro x hx
      apply Real.exp_le_exp.2
      have : α * (x - μ) ^ 2 ≤ t * (x - μ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      nlinarith
    set S : Set ℝ := {x | 0 ≤ μ * x}
    have hS : MeasurableSet S := measurableSet_le measurable_const (measurable_const.mul measurable_id)
    have hint : IntegrableOn (fun _ : ℝ => Real.exp (-t * μ ^ 2)) S := by
      refine Integrable.mono' h.integrableOn (by fun_prop) ?_
      refine (ae_restrict_iff' hS).2 (ae_of_all _ fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hlow x hx
    rw [integrableOn_const_iff] at hint
    rcases hint with h0 | hfin
    · simp at h0
    · have htop : volume S = ⊤ := by
        rcases le_total 0 μ with hμ | hμ
        · apply measure_mono_top (s₁ := Set.Ici 0)
          · intro x hx; exact mul_nonneg hμ hx
          · exact Real.volume_Ici
        · apply measure_mono_top (s₁ := Set.Iic 0)
          · intro x hx; exact mul_nonneg_of_nonpos_of_nonpos hμ hx
          · exact Real.volume_Iic
      rw [htop] at hfin
      exact lt_irrefl _ hfin
  · intro hb
    refine Integrable.mono'
      ((integrable_exp_neg_mul_sq (by linarith : 0 < (α - t) / 2)).const_mul
        (Real.exp (2 * α ^ 2 * μ ^ 2 / (α - t)))) (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith [key_ineq_upper α t μ x hαpos.le hb]

end OMA.S_mo_376538.Aux

namespace OMA.S_mo_376538.Aux2

open MeasureTheory ProbabilityTheory OMA.S_mo_376538

theorem abs_signed_le {n : ℕ} (s : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) :
    |signedSum s x| ≤ absSum x := by
  unfold signedSum absSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  unfold signWeight
  split_ifs <;> simp

theorem exists_signed_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∃ s : Fin n → Bool, signedSum s x = absSum x := by
  refine ⟨fun i => decide (0 ≤ x i), ?_⟩
  unfold signedSum absSum
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold signWeight
  by_cases h : 0 ≤ x i
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (lt_of_not_ge h)]

noncomputable def signedCLM {n : ℕ} (s : Fin n → Bool) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := signedSum s
      map_add' := fun x y => by
        unfold signedSum
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        unfold signedSum
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }

theorem signedCLM_apply {n : ℕ} (s : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) :
    signedCLM s x = signedSum s x := rfl

theorem continuous_signedSum {n : ℕ} (s : Fin n → Bool) : Continuous (signedSum s) :=
  (signedCLM s).continuous

theorem continuous_absSum (n : ℕ) : Continuous (absSum (n := n)) := by
  unfold absSum
  refine continuous_finsetSum _ fun i _ => ?_
  exact (PiLp.continuous_apply 2 _ i).abs

end OMA.S_mo_376538.Aux2

open MeasureTheory ProbabilityTheory OMA.S_mo_376538.Aux OMA.S_mo_376538.Aux2 in
theorem OMA.solution : type_of% @OMA.S_mo_376538.main := by
  intro n Ω _ P X hX t ht
  have hXm := hX.aemeasurable
  have hY : ∀ s : Fin n → Bool,
      (Integrable (fun ω => Real.exp (t * OMA.S_mo_376538.signedSum s (X ω) ^ 2)) P ↔
        2 * t * Var[fun ω => OMA.S_mo_376538.signedSum s (X ω); P] < 1) := by
    intro s
    have hG : HasGaussianLaw (fun ω => OMA.S_mo_376538.signedSum s (X ω)) P :=
      hX.map_fun (signedCLM s)
    have hYm : AEMeasurable (fun ω => OMA.S_mo_376538.signedSum s (X ω)) P :=
      (continuous_signedSum s).measurable.comp_aemeasurable hXm
    have hmap := hG.map_eq_gaussianReal
    have h1 := (integrable_map_measure (f := fun ω => OMA.S_mo_376538.signedSum s (X ω))
      (g := fun x : ℝ => Real.exp (t * x ^ 2))
      (by fun_prop) hYm)
    rw [hmap] at h1
    rw [Function.comp_def] at h1
    rw [← h1, gauss1 _ _ t ht, Real.coe_toNNReal _ (variance_nonneg _ _)]
  constructor
  · intro h s
    rw [← hY s]
    refine h.mono ?_ (ae_of_all _ fun ω => ?_)
    · exact (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_signedSum s).pow 2))).comp_aestronglyMeasurable hXm.aestronglyMeasurable
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_left _ ht.le
      rw [← sq_abs (OMA.S_mo_376538.signedSum s (X ω))]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_signed_le s (X ω)) 2
  · intro h
    have hsum : Integrable (fun ω => ∑ s : Fin n → Bool,
        Real.exp (t * OMA.S_mo_376538.signedSum s (X ω) ^ 2)) P :=
      integrable_finsetSum _ fun s _ => (hY s).2 (h s)
    refine hsum.mono ?_ (ae_of_all _ fun ω => ?_)
    · exact (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_absSum n).pow 2))).comp_aestronglyMeasurable hXm.aestronglyMeasurable
    · obtain ⟨s0, hs0⟩ := exists_signed_eq (X ω)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty), ← hs0]
      exact Finset.single_le_sum (f := fun s => Real.exp (t * OMA.S_mo_376538.signedSum s (X ω) ^ 2))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ s0)
