import OMAStatements.S_mo_479292

open MeasureTheory Filter Topology OMA.S_mo_479292

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479292.main) := by
  rintro ⟨α, hα0, hα1, φ, hφpos, hφ, hmain⟩
  have hpor : DirPorous α ({0} : Set UnitAddCircle) := by
    refine ⟨min (1 / 2) ((1 / 2 : ℝ) ^ α⁻¹), lt_min (by norm_num) (by positivity), ?_⟩
    intro θ hθ ε hε hεlt
    rw [Set.mem_singleton_iff] at hθ
    subst hθ
    have hε1 : ε < 1 / 2 := lt_of_lt_of_le hεlt (min_le_left _ _)
    have hε2 : ε ^ α < 1 / 2 := by
      have h := Real.rpow_lt_rpow hε.le (lt_of_lt_of_le hεlt (min_le_right _ _)) hα0
      rwa [Real.rpow_inv_rpow (by norm_num) hα0.ne'] at h
    have hεα0 : 0 ≤ ε ^ α := Real.rpow_nonneg hε.le α
    refine ⟨ε / 2, ε / 2 + ε ^ α, by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [Set.disjoint_singleton_right]
      rintro ⟨s, ⟨hs1, hs2⟩, hs⟩
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hs
      rw [zsmul_eq_mul, mul_one] at hn
      have h0 : (0 : ℝ) < n := by rw [hn]; linarith
      have h1 : (n : ℝ) < 1 := by rw [hn]; linarith
      have h0' : 0 < n := by exact_mod_cast h0
      have h1' : n < 1 := by exact_mod_cast h1
      omega
    · have hmem : ((ε / 2 : ℝ) : UnitAddCircle) ∈ arc (ε / 2) (ε / 2 + ε ^ α) :=
        ⟨ε / 2, ⟨le_rfl, by linarith⟩, rfl⟩
      refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
      rw [dist_comm, dist_zero_right, AddCircle.norm_eq]
      have hr : round ((1 : ℝ)⁻¹ * (ε / 2)) = 0 := by
        rw [inv_one, one_mul, round_eq_zero_iff, Set.mem_Ico]
        constructor <;> linarith
      rw [hr, Int.cast_zero, zero_mul, sub_zero, abs_of_pos (by linarith)]
      linarith
  obtain ⟨C, hC⟩ := hmain (Measure.dirac 0) inferInstance {0} isClosed_singleton hpor (by
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
    simp)
  have hlim : Tendsto (fun n => C * φ n) atTop (𝓝 0) := by
    simpa using hφ.const_mul C
  have hev := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨n, h1, h2⟩ := (hC.and hev).exists
  rw [integral_dirac, fourier_eval_zero, norm_one] at h1
  linarith
