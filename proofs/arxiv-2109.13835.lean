import OMAStatements.S_arxiv_2109_13835

open Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13835.main := by
  intro G _ dilate hdilate γ blowDown hγ scale hscale _ hlim
  rw [isometry_iff_dist_eq]
  intro x y
  let a : ℝ := min x y
  let b : ℝ := max x y
  have hx_mem : x ∈ Set.Icc a b := ⟨min_le_left x y, le_max_left x y⟩
  have hy_mem : y ∈ Set.Icc a b := ⟨min_le_right x y, le_max_right x y⟩
  have htx := (hlim a b).tendsto_at hx_mem
  have hty := (hlim a b).tendsto_at hy_mem
  have htdist := htx.dist hty
  have hconst : ∀ n : ℕ,
      dist (dilate (scale n)⁻¹ (γ (scale n * x)))
        (dilate (scale n)⁻¹ (γ (scale n * y))) = dist x y := by
    intro n
    have hpos : 0 < scale n := hscale n
    rw [hdilate (scale n)⁻¹ (inv_pos.mpr hpos), hγ.dist_eq, Real.dist_eq, Real.dist_eq,
      ← mul_sub, abs_mul, abs_of_pos hpos, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have htdist' : Tendsto (fun _ : ℕ => dist x y) atTop (nhds (dist (blowDown x) (blowDown y))) := by
    simpa [hconst] using htdist
  exact tendsto_nhds_unique htdist' tendsto_const_nhds
