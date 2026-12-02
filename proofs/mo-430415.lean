import OMAStatements.S_mo_430415

open OMA.S_mo_430415

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430415.main) := by
  intro h
  let q : Space := EuclideanSpace.single 0 3
  let a : (n : ℕ) → Fin n → Space := fun n i => if (i : ℕ) = 0 then 0 else q
  obtain ⟨Z, -, hZ⟩ := h a
  let b0 : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
  let b1 : ContDiffBump q := ⟨1, 2, by norm_num, by norm_num⟩
  have hdist : dist q (0 : Space) = 3 := by
    rw [dist_zero_right]
    simp [q]
  have t0 : Test b0 := by
    unfold Test
    exact ⟨b0.contDiff, b0.hasCompactSupport⟩
  have t1 : Test b1 := by
    unfold Test
    exact ⟨b1.contDiff, b1.hasCompactSupport⟩
  let f : Fin 2 → Space → ℝ := ![b0, b1]
  have hf : ∀ j, Test (f j) := by
    intro j
    fin_cases j
    · exact t0
    · exact t1
  obtain ⟨hcd, hder⟩ := hZ 2 f hf
  have hsym := hcd.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    first
    | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤)
    | exact WithTop.coe_le_coe.mpr le_top
    | norm_cast)
  have h00 : b0 0 = 1 := b0.one_of_mem_closedBall (Metric.mem_closedBall_self b0.rIn_pos.le)
  have h11 : b1 q = 1 := b1.one_of_mem_closedBall (Metric.mem_closedBall_self b1.rIn_pos.le)
  have h01 : b0 q = 0 := b0.zero_of_le_dist (by
    show (2 : ℝ) ≤ dist q 0
    rw [hdist]; norm_num)
  have h10 : b1 0 = 0 := b1.zero_of_le_dist (by
    show (2 : ℝ) ≤ dist 0 q
    rw [dist_comm, hdist]; norm_num)
  have e1 := hder 2 ![![1, 0], ![0, 1]]
  have e2 := hder 2 ![![0, 1], ![1, 0]]
  have r1 : (∏ i : Fin 2, ((∑ j, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i j *
      f j (a 2 i) : ℝ) : ℂ)) = 1 := by
    simp [Fin.prod_univ_two, Fin.sum_univ_two, f, a, h00, h11]
  have r2 : (∏ i : Fin 2, ((∑ j, (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℝ) i j *
      f j (a 2 i) : ℝ) : ℂ)) = 0 := by
    simp [Fin.prod_univ_two, Fin.sum_univ_two, f, a, h01, h10]
  rw [iteratedFDeriv_two_apply, r1] at e1
  rw [iteratedFDeriv_two_apply, r2] at e2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2
  rw [hsym] at e1
  rw [e1] at e2
  exact one_ne_zero e2
