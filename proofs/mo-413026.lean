import OMAStatements.S_mo_413026
import Mathlib

namespace OMA.S_mo_413026.Aux
open MeasureTheory InformationTheory
open scoped ENNReal NNReal

lemma pointwise (p q : ℝ≥0) (hq : q ≠ 0) :
    (q : ℝ≥0∞) * ENNReal.ofReal (klFun (((p : ℝ≥0∞) / (q : ℝ≥0∞)).toReal)) =
      OMA.S_mo_413026.entropyBregman p q := by
  unfold OMA.S_mo_413026.entropyBregman
  rw [if_neg hq]
  have hq' : (0 : ℝ) < q := by positivity
  have hd : deriv OMA.S_mo_413026.entropyDensity (q : ℝ) = Real.log q + 1 := by
    unfold OMA.S_mo_413026.entropyDensity
    exact Real.deriv_mul_log hq'.ne'
  rw [hd]
  have ht : (((p : ℝ≥0∞) / (q : ℝ≥0∞)).toReal) = (p : ℝ) / q := by
    rw [ENNReal.toReal_div]; simp
  rw [ht, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hq'.le]
  congr 1
  unfold OMA.S_mo_413026.entropyDensity
  rw [klFun_apply]
  by_cases hp : (p : ℝ) = 0
  · rw [hp]; simp; ring
  · rw [Real.log_div hp hq'.ne']
    field_simp
    ring

end OMA.S_mo_413026.Aux

open MeasureTheory InformationTheory in
open scoped ENNReal NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_413026.main := by
  intro α _ base p q hp hq hp1 hq1
  set P := base.withDensity (fun x ↦ (p x : ℝ≥0∞)) with hPdef
  set Q := base.withDensity (fun x ↦ (q x : ℝ≥0∞)) with hQdef
  have hpm : Measurable (fun x ↦ (p x : ℝ≥0∞)) := hp.coe_nnreal_ennreal
  have hqm : Measurable (fun x ↦ (q x : ℝ≥0∞)) := hq.coe_nnreal_ennreal
  have : IsFiniteMeasure P := isFiniteMeasure_withDensity (by rw [hp1]; simp)
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity (by rw [hq1]; simp)
  set S := {x | q x = 0 ∧ p x ≠ 0} with hSdef
  have hS : MeasurableSet S :=
    (hq (measurableSet_singleton 0)).inter (hp (measurableSet_singleton 0)).compl
  by_cases h0 : base S = 0
  · -- P = Q.withDensity (p / q)
    set g : α → ℝ≥0∞ := fun x ↦ (p x : ℝ≥0∞) / (q x : ℝ≥0∞) with hg
    have hgm : Measurable g := hpm.div hqm
    have hPQ : P = Q.withDensity g := by
      rw [hQdef, ← withDensity_mul base hqm hgm]
      apply withDensity_congr_ae
      have : ∀ᵐ x ∂base, x ∉ S := measure_eq_zero_iff_ae_notMem.mp h0
      filter_upwards [this] with x hx
      simp only [hSdef, Set.mem_ofPred_eq, not_and, not_not] at hx
      simp only [Pi.mul_apply, hg]
      by_cases hqx : q x = 0
      · simp [hqx, hx hqx]
      · rw [ENNReal.mul_div_cancel]
        · simpa using hqx
        · simp
    have hac : P ≪ Q := by rw [hPQ]; exact withDensity_absolutelyContinuous _ _
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    have hrn : P.rnDeriv Q =ᵐ[Q] g := by rw [hPQ]; exact Measure.rnDeriv_withDensity Q hgm
    have hae : ∀ᵐ x ∂Q, ENNReal.ofReal (klFun (P.rnDeriv Q x).toReal) =
        ENNReal.ofReal (klFun (g x).toReal) := hrn.mono fun x hx ↦ by rw [hx]
    rw [lintegral_congr_ae hae]
    rw [hQdef, lintegral_withDensity_eq_lintegral_mul base hqm
      (by fun_prop : Measurable fun x ↦ ENNReal.ofReal (klFun (g x).toReal))]
    apply lintegral_congr_ae
    have : ∀ᵐ x ∂base, x ∉ S := measure_eq_zero_iff_ae_notMem.mp h0
    filter_upwards [this] with x hx
    simp only [hSdef, Set.mem_ofPred_eq, not_and, not_not] at hx
    simp only [Pi.mul_apply, hg]
    by_cases hqx : q x = 0
    · simp [hqx, hx hqx, OMA.S_mo_413026.entropyBregman]
    · exact OMA.S_mo_413026.Aux.pointwise (p x) (q x) hqx
  · have hnac : ¬ P ≪ Q := by
      intro hac
      have hQS : Q S = 0 := by
        rw [hQdef, withDensity_apply _ hS]
        rw [setLIntegral_congr_fun hS (g := fun _ ↦ (0 : ℝ≥0∞)) (fun x hx ↦ by simp [hx.1])]
        simp
      have hPS : P S = 0 := hac hQS
      rw [hPdef, withDensity_apply _ hS, lintegral_eq_zero_iff hpm] at hPS
      have hF : ∀ᵐ x ∂(base.restrict S), False := by
        filter_upwards [hPS, ae_restrict_mem hS] with x h1 h2
        exact h2.2 (by simpa using h1)
      rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hF
      exact h0 hF
    rw [klDiv_of_not_ac hnac]
    symm
    rw [← top_le_iff]
    calc (∞ : ℝ≥0∞) = ∫⁻ x in S, (∞ : ℝ≥0∞) ∂base := by
          rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.top_mul h0]
      _ = ∫⁻ x in S, OMA.S_mo_413026.entropyBregman (p x) (q x) ∂base := by
          apply setLIntegral_congr_fun hS
          intro x hx
          simp [OMA.S_mo_413026.entropyBregman, hx.1, hx.2]
      _ ≤ _ := setLIntegral_le_lintegral S _

