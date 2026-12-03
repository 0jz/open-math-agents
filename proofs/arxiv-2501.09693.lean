import OMAStatements.S_arxiv_2501_09693

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_09693.main := by
  intro α ℓ hα_mono hα_le μ hμ_nonneg hμ_sum β hβ
  have htail_sum : ∀ n : ℕ, Summable (fun j => μ (n + j)) := fun n =>
    hμ_sum.comp_injective (add_right_injective n)
  have hβ_nonneg : ∀ n : ℕ, 0 ≤ β n := fun n => by
    rw [hβ n]
    exact tsum_nonneg (fun j => hμ_nonneg (n + j))
  have hβ_step : ∀ n : ℕ, β n = μ n + β (n + 1) := fun n => by
    rw [hβ n, hβ (n + 1), (htail_sum n).tsum_eq_zero_add]
    simp only [add_zero]
    congr 1
    refine tsum_congr fun j => ?_
    congr 1
    omega
  have hβ_eq_sub : ∀ N : ℕ, β N = (∑' j, μ j) - ∑ j ∈ Finset.range N, μ j := fun N => by
    have h := hμ_sum.sum_add_tsum_nat_add N
    have hshift : ∑' j, μ (j + N) = β N := by
      rw [hβ N]
      exact tsum_congr fun j => by congr 1; omega
    linarith
  have hβ_tendsto : Tendsto β atTop (nhds 0) := by
    have h1 : Tendsto (fun N => (∑' j, μ j) - ∑ j ∈ Finset.range N, μ j) atTop
        (nhds ((∑' j, μ j) - ∑' j, μ j)) :=
      tendsto_const_nhds.sub hμ_sum.hasSum.tendsto_sum_nat
    simp only [sub_self] at h1
    exact h1.congr (fun N => (hβ_eq_sub N).symm)
  let M : ℝ := max |α 0| |ℓ|
  have hα_abs : ∀ n : ℕ, |α n| ≤ M := fun n => by
    have hlo : α 0 ≤ α n := hα_mono (Nat.zero_le n)
    have hhi : α n ≤ ℓ := hα_le n
    rw [abs_le]
    constructor
    · have : -|α 0| ≤ α 0 := neg_abs_le (α 0)
      have : |α 0| ≤ M := le_max_left _ _
      linarith
    · have : ℓ ≤ |ℓ| := le_abs_self ℓ
      have : |ℓ| ≤ M := le_max_right _ _
      linarith
  have hμα_sum : Summable (fun n => μ n * α n) := by
    refine Summable.of_norm_bounded (hμ_sum.mul_right M) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ_nonneg n)]
    exact mul_le_mul_of_nonneg_left (hα_abs n) (hμ_nonneg n)
  have hrem_tendsto : Tendsto (fun N => α N * β N) atTop (nhds 0) := by
    have hbound : Tendsto (fun N => M * β N) atTop (nhds 0) := by
      simpa using hβ_tendsto.const_mul M
    refine squeeze_zero_norm (fun N => ?_) hbound
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hβ_nonneg N)]
    exact mul_le_mul_of_nonneg_right (hα_abs N) (hβ_nonneg N)
  have hsbp : ∀ N : ℕ,
      α 0 * β 0 + ∑ n ∈ Finset.range N, (α (n + 1) - α n) * β (n + 1) =
        (∑ n ∈ Finset.range N, μ n * α n) + α N * β N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih, hβ_step N]
      ring
  have hpart_tendsto :
      Tendsto (fun N => ∑ n ∈ Finset.range N, (α (n + 1) - α n) * β (n + 1)) atTop
        (nhds ((∑' n, μ n * α n) - α 0 * β 0)) := by
    have h1 : Tendsto (fun N => (∑ n ∈ Finset.range N, μ n * α n) + α N * β N - α 0 * β 0)
        atTop (nhds ((∑' n, μ n * α n) + 0 - α 0 * β 0)) :=
      (hμα_sum.hasSum.tendsto_sum_nat.add hrem_tendsto).sub tendsto_const_nhds
    simp only [add_zero] at h1
    refine h1.congr fun N => ?_
    linarith [hsbp N]
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ (α (n + 1) - α n) * β (n + 1) := fun n =>
    mul_nonneg (sub_nonneg.mpr (hα_mono (Nat.le_succ n))) (hβ_nonneg (n + 1))
  have hhas : HasSum (fun n => (α (n + 1) - α n) * β (n + 1))
      ((∑' n, μ n * α n) - α 0 * β 0) :=
    (hasSum_iff_tendsto_nat_of_nonneg hterm_nonneg _).mpr hpart_tendsto
  exact ⟨hhas.summable, by rw [hhas.tsum_eq]; ring⟩
