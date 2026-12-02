import OMAStatements.S_mo_389353

theorem OMA.solution : type_of% @OMA.S_mo_389353.main := by
  intro X _ _ f V _ hVdec _ z _ N havoid r hr ε _ hε
  rintro ⟨n, y, hy0, hyn, hstep⟩
  set x₀ : X := f^[N] z
  set c₀ : ℝ := V x₀
  set c₁ : ℝ := V (f x₀)
  have hc₁_notmem : c₁ ∉ V '' {p : X | f p = p} := by
    intro hm
    have h1 := havoid (N + 1) (by omega) c₁ hm
    have heq : f^[N + 1] z = f x₀ := Function.iterate_succ_apply' f N z
    rw [heq] at h1
    exact h1 Set.right_mem_uIcc
  have hc₀_notmem : c₀ ∉ V '' {p : X | f p = p} := by
    intro hm
    exact havoid N le_rfl c₀ hm Set.left_mem_uIcc
  have hfx₀_ne : f x₀ ≠ x₀ := fun h => hc₀_notmem ⟨x₀, h, rfl⟩
  have hc₁_lt : c₁ < c₀ := hVdec x₀ hfx₀_ne
  have hr₁ := (hr c₁ hc₁_notmem).2
  have hbound : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 →
      V (y i) < c₁ + r c₁ ∧ V (y i) < c₀ := by
    intro i hi1 hin
    induction i with
    | zero => omega
    | succ m ih =>
      have hm_le : m ≤ n := by omega
      have hdist := hstep m hm_le
      have hdiff := hε (f (y m)) (y (m + 1)) hdist
      have hdiff1 : |V (f (y m)) - V (y (m + 1))| < r c₁ :=
        lt_of_lt_of_le hdiff (le_trans (min_le_left _ _) (min_le_left _ _))
      have hdiff2 : |V (f (y m)) - V (y (m + 1))| < (c₀ - c₁) / 2 :=
        lt_of_lt_of_le hdiff (min_le_right _ _)
      have hfy_le : V (f (y m)) ≤ c₁ := by
        rcases m with _ | k
        · rw [hy0]
        · exact le_of_lt (hr₁ (y (k + 1)) (ih (by omega) (by omega)).1)
      have h1 : V (y (m + 1)) - V (f (y m)) < r c₁ := by
        linarith [(abs_lt.mp hdiff1).1]
      have h2 : V (y (m + 1)) - V (f (y m)) < (c₀ - c₁) / 2 := by
        linarith [(abs_lt.mp hdiff2).1]
      exact ⟨by linarith, by linarith⟩
  have hlast := (hbound (n + 1) (by omega) le_rfl).2
  rw [hyn] at hlast
  exact lt_irrefl c₀ hlast
