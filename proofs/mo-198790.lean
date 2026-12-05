import OMAStatements.S_mo_198790
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_198790

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198790.main) := by
  rintro ⟨-, h⟩
  have hu : uniformCoordinate = 0 := by
    unfold uniformCoordinate
    rw [uniformOn_eq_zero]
    left
    apply Set.Icc_infinite
    have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hc : ∀ n : ℕ, 0 < n → cubeLaw 1 n = 0 := by
    intro n hn
    unfold cubeLaw
    rw [hu]
    apply Measure.measure_univ_eq_zero.1
    rw [Measure.pi_univ]
    exact Finset.prod_eq_zero (Finset.mem_univ ((0 : Fin 1), (⟨0, hn⟩ : Fin n))) (by simp)
  have h1 := h 1 (BoundedContinuousFunction.const _ 1)
  have hev : (fun n : ℕ => ∫ x, (BoundedContinuousFunction.const (Fin 1 → ℝ) (1 : ℝ))
      (blockSums 1 n x) ∂cubeLaw 1 n) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hc n hn]
    simp
  have h2 := Tendsto.congr' hev h1
  have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
  haveI : IsProbabilityMeasure (gaussianVector 1) := by
    unfold gaussianVector
    infer_instance
  simp at h3
