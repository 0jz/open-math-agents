import OMAStatements.S_mo_429948
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_429948.main := by
  intro q hq G
  have hGd : IsGδ G := by
    refine IsGδ.iInter fun n => ?_
    exact (isOpen_iUnion fun i => isOpen_Ioo).isGδ
  have hQ : Set.range ((↑) : ℚ → ℝ) ⊆ G := by
    rintro _ ⟨r, rfl⟩
    obtain ⟨i, rfl⟩ := hq r
    refine Set.mem_iInter.2 fun n => Set.mem_iUnion.2 ⟨i, ?_⟩
    have : (0:ℝ) < 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)) := by positivity
    constructor <;> linarith
  refine ⟨hGd, ?_, ?_⟩
  · have hb : ∀ n : ℕ, volume G ≤ ENNReal.ofReal (1 / ((n:ℝ) + 1)) := by
      intro n
      calc volume G ≤ volume (⋃ i : ℕ,
            Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
              ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))) :=
            measure_mono (Set.iInter_subset _ n)
        _ ≤ ∑' i : ℕ, volume (Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
              ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))) := measure_iUnion_le _
        _ = ∑' i : ℕ, ENNReal.ofReal ((1 / ((n:ℝ) + 1)) / 2 / 2 ^ i) := by
            congr 1; ext i; rw [Real.volume_Ioo]; congr 1
            rw [pow_add]; field_simp; ring
        _ = ENNReal.ofReal (∑' i : ℕ, (1 / ((n:ℝ) + 1)) / 2 / 2 ^ i) := by
            rw [ENNReal.ofReal_tsum_of_nonneg]
            · intro i; positivity
            · simpa [div_eq_mul_inv, mul_comm] using
                (summable_geometric_two.mul_left ((1 / ((n:ℝ) + 1)) / 2))
        _ = ENNReal.ofReal (1 / ((n:ℝ) + 1)) := by rw [tsum_geometric_two']
    have ht : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n:ℝ) + 1))) Filter.atTop
        (nhds 0) := by
      have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using this
    exact le_antisymm (ge_of_tendsto' ht hb) bot_le
  · have h1 : G ∈ residual ℝ :=
      residual_of_dense_Gδ hGd (Rat.isDenseEmbedding_coe_real.dense.mono hQ)
    have h2 : G \ Set.range ((↑) : ℚ → ℝ) ∈ residual ℝ := by
      filter_upwards [h1, eventually_residual_irrational] with x hx hirr
      exact ⟨hx, hirr⟩
    exact dense_of_mem_residual h2
