import OMAStatements.S_mo_47849

open OMA.S_mo_47849

set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47849.main) := by
  intro h
  have Qpos : ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) → 0 < u ^ 2 + 3 / 2 * u * v + v ^ 2 := by
    intro u v huv
    by_cases hv : v = 0
    · subst hv
      have hu : u ≠ 0 := by tauto
      have : 0 < u ^ 2 := lt_of_le_of_ne (sq_nonneg u) (Ne.symm (pow_ne_zero 2 hu))
      nlinarith
    · have : 0 < v ^ 2 := lt_of_le_of_ne (sq_nonneg v) (Ne.symm (pow_ne_zero 2 hv))
      nlinarith [sq_nonneg (u + 3 / 4 * v)]
  set F : ℝ × ℝ → ℝ := fun q => -((q.1 - 23 / 10) ^ 2 + 3 / 2 * (q.1 - 23 / 10) * (q.2 - 31 / 10)
    + (q.2 - 31 / 10) ^ 2) with hF
  have hint : (0 < ((23 / 10 : ℝ), (31 / 10 : ℝ)).1 ∧ ((23 / 10 : ℝ), (31 / 10 : ℝ)).1 < (6 : ℕ) ∧
      0 < ((23 / 10 : ℝ), (31 / 10 : ℝ)).2 ∧ ((23 / 10 : ℝ), (31 / 10 : ℝ)).2 < (6 : ℕ)) := by
    norm_num
  have hFm : F ((23 / 10 : ℝ), (31 / 10 : ℝ)) = 0 := by simp only [hF]; norm_num
  have hmax : ∀ q, q ≠ ((23 / 10 : ℝ), (31 / 10 : ℝ)) → F q < F ((23 / 10 : ℝ), (31 / 10 : ℝ)) := by
    intro q hq
    have hne : q.1 - 23 / 10 ≠ 0 ∨ q.2 - 31 / 10 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hq
      ext
      · simp only; linarith [hc.1]
      · simp only; linarith [hc.2]
    have := Qpos _ _ hne
    rw [hFm]
    show -((q.1 - 23 / 10) ^ 2 + 3 / 2 * (q.1 - 23 / 10) * (q.2 - 31 / 10)
      + (q.2 - 31 / 10) ^ 2) < 0
    linarith
  have hdiff : Differentiable ℝ F := by simp only [hF]; fun_prop
  have hderiv : ∀ q, q ≠ ((23 / 10 : ℝ), (31 / 10 : ℝ)) → fderiv ℝ F q ≠ 0 := by
    intro q hq h0
    have key : ∀ v : ℝ × ℝ, fderiv ℝ F q v =
        -((2 * (q.1 - 23 / 10) + 3 / 2 * (q.2 - 31 / 10)) * v.1 +
          (3 / 2 * (q.1 - 23 / 10) + 2 * (q.2 - 31 / 10)) * v.2) := by
      intro v
      have hline : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
      have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (hdiff q).hasFDerivAt hline
        (by simp)
      have hx : HasDerivAt (fun t : ℝ => q.1 + t * v.1 - 23 / 10) v.1 0 := by
        simpa using (((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add q.1).sub_const (23 / 10)
      have hy : HasDerivAt (fun t : ℝ => q.2 + t * v.2 - 31 / 10) v.2 0 := by
        simpa using (((hasDerivAt_id (0:ℝ)).mul_const v.2).const_add q.2).sub_const (31 / 10)
      have h2 := (((hx.pow 2).add ((hx.const_mul (3 / 2)).mul hy)).add (hy.pow 2)).neg
      have heq : (F ∘ fun t : ℝ => q + t • v) = fun t => -((q.1 + t * v.1 - 23 / 10) ^ 2 +
          3 / 2 * (q.1 + t * v.1 - 23 / 10) * (q.2 + t * v.2 - 31 / 10) +
          (q.2 + t * v.2 - 31 / 10) ^ 2) := by
        funext t
        simp only [hF, Function.comp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]
      rw [heq] at h1
      rw [h1.unique h2]
      norm_num <;> ring
    have e1 := key (1, 0)
    have e2 := key (0, 1)
    rw [h0] at e1 e2
    norm_num at e1 e2
    apply hq
    ext
    · simp only; linarith
    · simp only; linarith
  have hconv : ∀ c : ℝ, StrictConvex ℝ {q : ℝ × ℝ | c ≤ F q} := by
    intro c x hx y hy hxy a b ha hb hab
    have hcont : Continuous F := hdiff.continuous
    refine interior_maximal (t := {q | c < F q}) (fun q (hq : c < F q) => le_of_lt hq)
      (isOpen_lt continuous_const hcont) ?_
    show c < F (a • x + b • y)
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hne : x.1 - y.1 ≠ 0 ∨ x.2 - y.2 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hxy
      ext
      · linarith [hc.1]
      · linarith [hc.2]
    have hQ := Qpos _ _ hne
    have key : F (a • x + (1 - a) • y) = a * F x + (1 - a) * F y + a * (1 - a) *
        ((x.1 - y.1) ^ 2 + 3 / 2 * (x.1 - y.1) * (x.2 - y.2) + (x.2 - y.2) ^ 2) := by
      simp only [hF, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hx' : c ≤ F x := hx
    have hy' : c ≤ F y := hy
    rw [key]
    have := mul_pos (mul_pos ha hb) hQ
    nlinarith [mul_le_mul_of_nonneg_left hx' ha.le, mul_le_mul_of_nonneg_left hy' hb.le]
  set W : ℕ → (ℤ × ℤ) × (ℤ × ℤ) := fun k =>
    [((2, 3), (3, 3)), ((3, 3), (3, 2)), ((3, 2), (4, 2)), ((4, 2), (4, 1)), ((4, 1), (3, 1)),
     ((3, 1), (3, 2)), ((3, 2), (3, 3)), ((3, 3), (2, 3)), ((2, 3), (2, 4)), ((2, 4), (1, 4)),
     ((1, 4), (1, 5)), ((1, 5), (0, 5)), ((0, 5), (0, 4)), ((0, 4), (1, 4)), ((1, 4), (2, 4)),
     ((2, 4), (2, 3))].getD (k % 16) ((0, 0), (0, 0)) with hW
  have hw0 : (W 0).2 - (W 0).1 ∈ dirs := by simp [hW, dirs]
  have hstep : ∀ k, IsStep 6 F (W k) (W (k + 1)) := by
    intro k
    have hk : (k + 1) % 16 = (k % 16 + 1) % 16 := by omega
    simp only [hW, hk]
    have hr : k % 16 < 16 := Nat.mod_lt _ (by norm_num)
    generalize k % 16 = r at hr ⊢
    interval_cases r <;> (unfold IsStep; norm_num [dirs, toR, cwRank, inBox, hF])
  have hper : W (0 + 16) = W 0 := rfl
  obtain ⟨i, j, hset, -⟩ := h 6 F ((23 / 10 : ℝ), (31 / 10 : ℝ)) hint hmax hdiff hderiv hconv W
    hw0 hstep 0 16 (by norm_num) hper
  have m1 : ((0 : ℤ), (5 : ℤ)) ∈ {x | ∃ k, 0 ≤ k ∧ x = (W k).2} := ⟨11, Nat.zero_le _, rfl⟩
  have m2 : ((4 : ℤ), (1 : ℤ)) ∈ {x | ∃ k, 0 ≤ k ∧ x = (W k).2} := ⟨3, Nat.zero_le _, rfl⟩
  rw [hset] at m1 m2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at m1 m2
  omega
