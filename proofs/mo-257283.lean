import OMAStatements.S_mo_257283
import Mathlib

namespace OMA.P_mo_257283

open OMA.S_mo_257283

private lemma outputNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) : 0 ≤ outputNorm A x :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma outputNorm_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    outputNorm A 0 = 0 := by
  simp [outputNorm, Matrix.mulVec_zero]

private lemma outputNorm_smul_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    outputNorm A ((t : ℂ) • x) = t * outputNorm A x := by
  unfold outputNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (A.mulVec (WithLp.ofLp ((t : ℂ) • x))) i =
      (t : ℂ) * (A.mulVec (WithLp.ofLp x)) i := by
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm]
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]

private lemma outputNorm_continuous {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Continuous (outputNorm A) := by
  unfold outputNorm
  refine continuous_finset_sum Finset.univ fun i _ => ?_
  refine Continuous.norm ?_
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finset_sum Finset.univ fun j _ => ?_
  exact continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) j))

end OMA.P_mo_257283

theorem OMA.solution : type_of% @OMA.S_mo_257283.main := by
  intro m n A b hb
  set S : Set (EuclideanSpace ℂ (Fin n)) := {x | ‖x‖ ≤ b}
  have hS_eq : S = Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) b := by
    ext x; simp [S, Metric.mem_closedBall, dist_zero_right]
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    exact isCompact_closedBall 0 b
  have hS_ne : S.Nonempty := ⟨0, by simp [S, hb]⟩
  obtain ⟨x₀, hx₀S, hx₀_max⟩ :=
    hS_compact.exists_isMaxOn hS_ne (OMA.P_mo_257283.outputNorm_continuous A).continuousOn
  refine ⟨x₀, hx₀S, ?_⟩
  ext t
  constructor
  · rintro ⟨x, hxS, rfl⟩
    exact ⟨OMA.P_mo_257283.outputNorm_nonneg A x, hx₀_max hxS⟩
  · rintro ⟨ht0, htle⟩
    by_cases h0 : OMA.S_mo_257283.outputNorm A x₀ = 0
    · have ht : t = 0 := le_antisymm (by linarith) ht0
      subst ht
      exact ⟨0, by simp [S, hb], OMA.P_mo_257283.outputNorm_zero A⟩
    · have hpos : 0 < OMA.S_mo_257283.outputNorm A x₀ :=
        lt_of_le_of_ne (OMA.P_mo_257283.outputNorm_nonneg A x₀) (Ne.symm h0)
      set r : ℝ := t / OMA.S_mo_257283.outputNorm A x₀
      have hr0 : 0 ≤ r := div_nonneg ht0 (le_of_lt hpos)
      have hr1 : r ≤ 1 := (div_le_one hpos).mpr htle
      refine ⟨(r : ℂ) • x₀, ?_, ?_⟩
      · show ‖(r : ℂ) • x₀‖ ≤ b
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]
        calc r * ‖x₀‖ ≤ 1 * b := mul_le_mul hr1 hx₀S (norm_nonneg _) zero_le_one
          _ = b := one_mul b
      · rw [OMA.P_mo_257283.outputNorm_smul_nonneg A x₀ hr0]
        exact div_mul_cancel₀ t h0
