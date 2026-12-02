import OMAStatements.S_mo_457345

open Set OMA.S_mo_457345

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457345.main) := by
  rintro ⟨C, hC⟩
  have hreg : RegularFlow (fun p : ℝ × ℝ => p.2) := by
    refine ⟨fun x => rfl, fun s t x => rfl, fun _ => 0, contDiff_const, fun t x => ?_⟩
    exact hasDerivAt_const t x
  have hlip : LipschitzOnWith 0 (fun p : ℝ × ℝ => p.2) (Icc (0:ℝ) 1 ×ˢ (∅ : Set ℝ)) := by
    intro p hp
    simp at hp
  obtain ⟨G, -, ⟨hbij, -⟩, hG⟩ := hC ℝ 1 ∅ 0 _ one_pos hreg hlip
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := hG (show ((0:ℝ), (0:ℝ)) ∈ Icc (0:ℝ) 1 ×ˢ (univ : Set ℝ) from ⟨h0, trivial⟩)
    (show ((0:ℝ), (1:ℝ)) ∈ Icc (0:ℝ) 1 ×ˢ (univ : Set ℝ) from ⟨h0, trivial⟩)
  rw [mul_zero, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, edist_eq_zero] at h1
  have h2 := (hbij 0 h0).1 h1
  norm_num at h2
