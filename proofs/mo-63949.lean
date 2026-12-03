import OMAStatements.S_mo_63949

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x hx
  have first (y : ℝ) (hy : p < y) : deriv (fun z : ℝ => |z - p|) y = 1 := by
    have hAffine : HasDerivAt (fun z : ℝ => z - p) 1 y :=
      (hasDerivAt_id' (x := y)).sub_const p
    refine (hAffine.congr_of_eventuallyEq ?_).deriv
    filter_upwards [eventually_gt_nhds hy] with z hz
    exact abs_of_pos (sub_pos.mpr hz)
  refine ⟨first x hx, ?_⟩
  refine ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact first y hy
