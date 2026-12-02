import OMAStatements.S_mse_511378

theorem OMA.solution : type_of% @OMA.S_mse_511378.main := by
  have hsum_nat : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 3) := by
    have h := hsum_nat.comp_injective Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ] using h
  have hlow : (6 : ℝ) / 5 < OMA.S_mse_511378.zetaThree := by
    have hle : ∑ n ∈ Finset.range 16, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 ≤ OMA.S_mse_511378.zetaThree :=
      hsum.sum_le_tsum (Finset.range 16) (fun n _ => by positivity)
    have hval : (6 : ℝ) / 5 < ∑ n ∈ Finset.range 16, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 := by
      norm_num [Finset.sum_range_succ]
    linarith
  have hhigh : OMA.S_mse_511378.zetaThree < (11 : ℝ) / 9 := by
    have htele : HasSum (fun n : ℕ => (1 : ℝ) / (2 * ((n : ℝ) + 2) * ((n : ℝ) + 3)) -
        (1 : ℝ) / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 4))) ((1 : ℝ) / 12) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hsum_eq : ∀ N : ℕ,
            ∑ n ∈ Finset.range N, ((1 : ℝ) / (2 * ((n : ℝ) + 2) * ((n : ℝ) + 3)) -
              (1 : ℝ) / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 4))) =
            (1 : ℝ) / 12 - (1 : ℝ) / (2 * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
          intro N
          induction N with
          | zero => norm_num
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
        simp_rw [hsum_eq]
        have hzero : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (2 * ((N : ℝ) + 2) * ((N : ℝ) + 3)))
            Filter.atTop (nhds 0) := by
          refine tendsto_const_nhds.div_atTop ?_
          have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) + 2) Filter.atTop Filter.atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          have h2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) + 3) Filter.atTop Filter.atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          exact (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) h1).atTop_mul_atTop₀ h2
        simpa using tendsto_const_nhds.sub hzero
      · intro n
        have hpos1 : (0 : ℝ) < 2 * ((n : ℝ) + 2) * ((n : ℝ) + 3) := by positivity
        have hpos2 : (0 : ℝ) < 2 * ((n : ℝ) + 3) * ((n : ℝ) + 4) := by positivity
        rw [sub_nonneg]
        apply one_div_le_one_div_of_le hpos1
        nlinarith
    have hsplit : OMA.S_mse_511378.zetaThree =
        (∑ n ∈ Finset.range 2, (1 : ℝ) / ((n : ℝ) + 1) ^ 3) +
        ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) + 1 : ℝ) ^ 3 := by
      unfold OMA.S_mse_511378.zetaThree
      simpa using (hsum.sum_add_tsum_nat_add 2).symm
    have htail_le : ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) + 1 : ℝ) ^ 3 ≤ (1 : ℝ) / 12 := by
      rw [← htele.tsum_eq]
      refine Summable.tsum_le_tsum (fun n => ?_) (hsum.comp_injective (add_left_injective 2)) htele.summable
      have h1 : (0 : ℝ) < ((n : ℝ) + 2) := by positivity
      have h2 : (0 : ℝ) < ((n : ℝ) + 3) := by positivity
      have h3 : (0 : ℝ) < ((n : ℝ) + 4) := by positivity
      push_cast
      have hsub : (1 : ℝ) / (2 * ((n : ℝ) + 2) * ((n : ℝ) + 3)) -
          (1 : ℝ) / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 4)) =
          1 / (((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
        field_simp
        ring
      rw [hsub]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have hfin : ∑ n ∈ Finset.range 2, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 = 9 / 8 := by
      norm_num [Finset.sum_range_succ]
    linarith
  refine ⟨hlow, hhigh, ?_⟩
  intro a b hb0 hb10 heq
  rw [heq] at hlow hhigh
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb0
  have h1 : (6 : ℝ) * (b : ℝ) < 5 * (a : ℝ) := by
    have := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5) hb').mp hlow
    linarith
  have h2 : (9 : ℝ) * (a : ℝ) < 11 * (b : ℝ) := by
    have := (div_lt_div_iff₀ hb' (by norm_num : (0 : ℝ) < 9)).mp hhigh
    linarith
  have h1' : (6 : ℤ) * (b : ℤ) < 5 * a := by exact_mod_cast h1
  have h2' : (9 : ℤ) * a < 11 * (b : ℤ) := by exact_mod_cast h2
  omega
