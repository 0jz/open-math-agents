import OMAStatements.S_arxiv_2610_22550

open scoped BigOperators
open OMA.S_arxiv_2610_22550

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22550.main := by
  intro ι _ w x t hw
  let μ := mean w x
  let y : ι → ℝ := fun i => μ + t * (x i - μ)
  change variance w y = t ^ 2 * variance w x
  have hcenter : (∑ i, w i * (x i - μ)) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    exact sub_self μ
  have hmean : mean w y = μ := by
    calc
      mean w y = ∑ i, (w i * μ + t * (w i * (x i - μ))) := by
        unfold mean
        apply Finset.sum_congr rfl
        intro i _
        dsimp [y]
        ring
      _ = μ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw, hcenter]
        simp
  unfold variance
  rw [hmean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change w i * (μ + t * (x i - μ) - μ) ^ 2 = t ^ 2 * (w i * (x i - μ) ^ 2)
  ring
