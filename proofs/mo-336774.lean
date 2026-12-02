import OMAStatements.S_mo_336774

open Set

theorem OMA.solution : type_of% @OMA.S_mo_336774.main := by
  intro E _ _ U hU_open hU0 hU_conv hU_bdd
  have hU_nhds : U ∈ nhds (0 : E) := hU_open.mem_nhds hU0
  have hU_abs : Absorbent ℝ U := absorbent_nhds_zero hU_nhds
  have hball : {x : E | gauge U x < 1} = U :=
    setOfPred_gauge_lt_one_eq_self_of_isOpen hU_conv hU0 hU_open
  have hsmul : ∀ (r : ℝ) (x : E), 0 ≤ r → gauge U (r • x) = r * gauge U x :=
    fun r x hr => gauge_smul_of_nonneg hr x
  refine ⟨?_, ?_, hsmul, ?_, hball⟩
  · exact continuous_gauge hU_conv hU_nhds
  · intro x
    refine ⟨gauge_nonneg x, ?_⟩
    constructor
    · intro hx
      by_contra hx0
      obtain ⟨R, hRU⟩ := hU_bdd.subset_ball (0 : E)
      have h0R : (0 : ℝ) < R := by
        have := hRU hU0
        simpa using this
      have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hr : 0 ≤ R / ‖x‖ := div_nonneg h0R.le hxnorm.le
      have hlt : gauge U ((R / ‖x‖) • x) < 1 := by
        rw [hsmul _ _ hr, hx, mul_zero]
        norm_num
      have hmem : (R / ‖x‖) • x ∈ U := by
        rw [← hball]
        exact hlt
      have hdist := hRU hmem
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr] at hdist
      rw [div_mul_cancel₀ _ hxnorm.ne'] at hdist
      exact lt_irrefl R hdist
    · rintro rfl
      exact gauge_zero
  · intro x y
    exact gauge_add_le hU_conv hU_abs x y
