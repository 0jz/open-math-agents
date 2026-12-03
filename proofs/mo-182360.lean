import OMAStatements.S_mo_182360

theorem OMA.solution : type_of% @OMA.S_mo_182360.main := by
  intro a b c d k hk hnorm
  refine ⟨by ring, ?_, ?_⟩
  · by_contra! hzero
    obtain ⟨hb, ha, hd, hc⟩ := hzero
    have hk_ne : k ≠ 0 := ne_of_gt hk
    have hb_zero : b = 0 := neg_eq_zero.mp hb
    have hd_zero : d = 0 := (mul_eq_zero.mp hd).resolve_left (neg_ne_zero.mpr hk_ne)
    have hc_zero : c = 0 := (mul_eq_zero.mp hc).resolve_left hk_ne
    simp [ha, hb_zero, hc_zero, hd_zero] at hnorm
  · have rotation (x y u : ℝ) :
        (x * Real.cos u - y * Real.sin u) ^ 2 +
          (x * Real.sin u + y * Real.cos u) ^ 2 = x ^ 2 + y ^ 2 := by
      calc
        _ = (x ^ 2 + y ^ 2) * (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
        _ = x ^ 2 + y ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    intro t
    exact ⟨rotation a b t, rotation c d (k * t)⟩
