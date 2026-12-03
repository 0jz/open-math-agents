import OMAStatements.S_mo_428554
import Mathlib

namespace OMA.W277

theorem sumshift (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
    push_cast
    rfl

theorem aux (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (1 - x ^ n) / (1 - x) = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
  have h1 : ∫ x in (0 : ℝ)..1, (1 - x ^ n) / (1 - x)
      = ∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range n, x ^ k := by
    apply intervalIntegral.integral_congr_ae
    have hae : ∀ᵐ x : ℝ, x ≠ 1 := by
      have : ({1}ᶜ : Set ℝ) ∈ MeasureTheory.ae MeasureTheory.volume :=
        MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton 1)
      exact this
    filter_upwards [hae] with x hx _
    have hx' : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    rw [div_eq_iff hx']
    have := geom_sum_mul x n
    linarith
  rw [h1, intervalIntegral.integral_finset_sum]
  · rw [← sumshift]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_pow]
    simp
  · intro k _
    exact (continuous_pow k).intervalIntegrable _ _

end OMA.W277

theorem OMA.solution : type_of% @OMA.S_mo_428554.main := OMA.W277.aux
