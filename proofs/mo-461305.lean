import OMAStatements.S_mo_461305
import Mathlib

namespace OMA.W233

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

lemma charFun_mix {n : ℕ} (w : Fin n → ℝ) (v : Fin n → ℝ≥0) (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    charFun (OMA.S_mo_461305.mixture w v) t =
      ((∑ i, w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ) := by
  unfold OMA.S_mo_461305.mixture
  rw [charFun_apply, integral_finsetSum_measure]
  · push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_smul_measure, ← charFun_apply, charFun_gaussianReal,
      ENNReal.toReal_ofReal (hw i)]
    rw [Complex.real_smul]
    congr 2
    simp
  · intro i _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact (integrable_const (1 : ℝ)).mono (by fun_prop) (Filter.Eventually.of_forall fun a => by
      rw [Complex.norm_exp_ofReal_mul_I]; simp)

end OMA.W233

open MeasureTheory ProbabilityTheory Filter Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_461305.main := by
  intro n w v hw hsum hv
  set f : ℝ → ℝ := fun t => ∑ i, w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)) with hf
  have hc : ∀ t, charFun (OMA.S_mo_461305.mixture w v) t = ((f t : ℝ) : ℂ) :=
    fun t => OMA.W233.charFun_mix w v hw t
  refine ⟨fun t => by rw [hc]; simp, ?_, ?_⟩
  · intro s hs t ht hst
    simp only [hc, Complex.ofReal_re]
    have hs0 : (0 : ℝ) < s := hs
    obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
      by_contra h
      push Not at h
      have : ∑ i, w i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
      linarith
    have hsq : s ^ 2 < t ^ 2 := by nlinarith
    have hterm : ∀ i, Real.exp (-((v i : ℝ) * t ^ 2 / 2)) < Real.exp (-((v i : ℝ) * s ^ 2 / 2)) := by
      intro i
      apply Real.exp_lt_exp.mpr
      have := hv i
      have hvi : (0 : ℝ) < v i := by exact_mod_cast this
      nlinarith
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (hterm i).le (hw i)
    · exact ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hterm j) hj⟩
  · have hlim : Tendsto f atTop (𝓝 0) := by
      have : (0 : ℝ) = ∑ i : Fin n, w i * 0 := by simp
      rw [this]
      refine tendsto_finsetSum _ (fun i _ => ?_)
      refine Tendsto.const_mul _ ?_
      refine Real.tendsto_exp_atBot.comp ?_
      have hvi : (0 : ℝ) < v i := by exact_mod_cast hv i
      refine tendsto_neg_atTop_atBot.comp ?_
      refine Tendsto.atTop_div_const (by norm_num) ?_
      refine Tendsto.const_mul_atTop hvi ?_
      exact tendsto_pow_atTop (by norm_num)
    have := (Complex.continuous_ofReal.tendsto 0).comp hlim
    simp only [Complex.ofReal_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp [hc]

