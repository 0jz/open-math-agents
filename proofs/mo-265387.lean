import OMAStatements.S_mo_265387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f hbdd
  ext v
  simp only [LinearMap.zero_apply]
  by_contra hfv
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp (hbdd Set.univ)
  have hmem : f (((|C| + 1) / f v) • v) ∈ f '' Set.univ := ⟨_, Set.mem_univ _, rfl⟩
  have hle : dist (f (((|C| + 1) / f v) • v)) 0 ≤ C := Metric.mem_closedBall.mp (hC hmem)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfv, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [abs_nonneg C])] at hle
  linarith [le_abs_self C]
