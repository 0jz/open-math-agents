import OMAStatements.S_mo_504633
import Mathlib

open MeasureTheory Metric
open scoped Pointwise

theorem OMA.key_aux (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) (hK : Convex ℝ K)
    (a : EuclideanSpace ℝ (Fin n)) (u : ℝ) (hu : 0 ≤ u) :
    volume (K + u • ({-a} + K)) = ENNReal.ofReal ((1 + u) ^ n) * volume K := by
  have h1 : K + u • ({-a} + K) = {-(u • a)} + (1 + u) • K := by
    rw [hK.add_smul zero_le_one hu, one_smul, smul_add, Set.smul_set_singleton, smul_neg,
      add_left_comm]
  rw [h1, Set.singleton_add, Set.image_add_left, measure_preimage_add, Measure.addHaar_smul,
    finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg (by linarith) n)]

theorem OMA.solution : type_of% @OMA.S_mo_504633.main := by
  intro n K hKc hK c d r ρ R hr hρ hR hin hout V W
  have hball : ∀ (a : EuclideanSpace ℝ (Fin n)) (q : ℝ), 0 < q →
      (r / q) • ({-a} + closedBall a q) = closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
    intro a q hq
    rw [singleton_add_closedBall, neg_add_cancel, smul_closedBall _ _ hq.le, smul_zero,
      Real.norm_of_nonneg (div_nonneg hr hq.le), div_mul_cancel₀ _ hq.ne']
  have hVfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have hWfin : volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ⊤ :=
    (hKc.add (isCompact_closedBall 0 r)).measure_lt_top.ne
  have hup : volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) ≤
      ENNReal.ofReal ((1 + r / ρ) ^ n) * volume K := by
    rw [← OMA.key_aux n K hK c (r / ρ) (div_nonneg hr hρ.le), ← hball c ρ hρ]
    exact measure_mono
      (Set.add_subset_add_left (Set.smul_set_mono (Set.add_subset_add_left hin)))
  have hlow : ENNReal.ofReal ((1 + r / R) ^ n) * volume K ≤
      volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
    rw [← OMA.key_aux n K hK d (r / R) (div_nonneg hr hR.le), ← hball d R hR]
    exact measure_mono
      (Set.add_subset_add_left (Set.smul_set_mono (Set.add_subset_add_left hout)))
  have hp1 : (0 : ℝ) ≤ (1 + r / ρ) ^ n :=
    pow_nonneg (by have := div_nonneg hr hρ.le; linarith) n
  have hp2 : (0 : ℝ) ≤ (1 + r / R) ^ n :=
    pow_nonneg (by have := div_nonneg hr hR.le; linarith) n
  have hup' : W ≤ (1 + r / ρ) ^ n * V := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin) hup
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp1] at h
  have hlow' : (1 + r / R) ^ n * V ≤ W := by
    have h := ENNReal.toReal_mono hWfin hlow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp2] at h
  constructor <;> linarith
