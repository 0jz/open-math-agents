import OMAStatements.S_arxiv_2309_14648

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_14648.main := by
  classical
  intro Ω nₓ n_z γ z
  have hne_set : ∀ y : Fin (nₓ + 1) → ℝ,
      (Finset.univ.filter fun i : Fin (nₓ + 1) => |y i| = ‖y‖).Nonempty := by
    intro y
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => ‖y i‖₊)
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    rw [Pi.norm_def]
    have : ‖y i‖ = ((‖y i‖₊ : NNReal) : ℝ) := rfl
    rw [Real.norm_eq_abs] at this
    rw [this]
    exact congrArg (fun x : NNReal => (x : ℝ)) hi.symm
  let j₀ : (Fin (nₓ + 1) → ℝ) → Fin (nₓ + 1) :=
    fun y => (Finset.univ.filter fun i : Fin (nₓ + 1) => |y i| = ‖y‖).min' (hne_set y)
  have hj₀_spec : ∀ y : Fin (nₓ + 1) → ℝ, |y (j₀ y)| = ‖y‖ := fun y =>
    (Finset.mem_filter.mp (Finset.min'_mem _ (hne_set y))).2
  have hj₀_eq_iff : ∀ (y : Fin (nₓ + 1) → ℝ) (i : Fin (nₓ + 1)),
      j₀ y = i ↔ |y i| = ‖y‖ ∧ ∀ k : Fin (nₓ + 1), k < i → |y k| ≠ ‖y‖ := by
    intro y i
    constructor
    · intro h
      refine ⟨h ▸ hj₀_spec y, fun k hki hkeq => ?_⟩
      have hk_mem : k ∈ Finset.univ.filter (fun m : Fin (nₓ + 1) => |y m| = ‖y‖) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkeq⟩
      have hle : j₀ y ≤ k := Finset.min'_le _ k hk_mem
      rw [h] at hle
      exact not_lt_of_ge hle hki
    · rintro ⟨hi, hlt⟩
      have hi_mem : i ∈ Finset.univ.filter (fun m : Fin (nₓ + 1) => |y m| = ‖y‖) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hle : j₀ y ≤ i := Finset.min'_le _ i hi_mem
      rcases lt_or_eq_of_le hle with hlt' | heq
      · exact absurd (hj₀_spec y) (hlt (j₀ y) hlt')
      · exact heq
  have hj₀_meas : Measurable j₀ := by
    refine measurable_to_countable' fun i => ?_
    have hpre : j₀ ⁻¹' {i} = {y : Fin (nₓ + 1) → ℝ | |y i| = ‖y‖} ∩
        ⋂ (k : Fin (nₓ + 1)) (_ : k < i), {y : Fin (nₓ + 1) → ℝ | |y k| ≠ ‖y‖} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_setOf_eq]
      exact hj₀_eq_iff y i
    rw [hpre]
    have h1 : MeasurableSet {y : Fin (nₓ + 1) → ℝ | |y i| = ‖y‖} :=
      (isClosed_eq ((continuous_apply i).abs) continuous_norm).measurableSet
    have h2 : MeasurableSet (⋂ (k : Fin (nₓ + 1)) (_ : k < i),
        {y : Fin (nₓ + 1) → ℝ | |y k| ≠ ‖y‖}) := by
      refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
      exact (isOpen_ne_fun ((continuous_apply k).abs) continuous_norm).measurableSet
    exact h1.inter h2
  let b₀ : (Fin (nₓ + 1) → ℝ) → ℝ := fun y => if 0 ≤ y (j₀ y) then 1 else -1
  have hb₀_meas : Measurable b₀ := by
    have hset : MeasurableSet {y : Fin (nₓ + 1) → ℝ | 0 ≤ y (j₀ y)} := by
      have heq : {y : Fin (nₓ + 1) → ℝ | 0 ≤ y (j₀ y)} =
          ⋃ i : Fin (nₓ + 1), (j₀ ⁻¹' {i}) ∩ {y : Fin (nₓ + 1) → ℝ | 0 ≤ y i} := by
        ext y
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff]
        constructor
        · intro h; exact ⟨j₀ y, rfl, h⟩
        · rintro ⟨i, rfl, h⟩; exact h
      rw [heq]
      refine MeasurableSet.iUnion fun i => ?_
      exact (hj₀_meas (MeasurableSet.singleton i)).inter
        ((isClosed_le continuous_const (continuous_apply i)).measurableSet)
    exact Measurable.ite hset measurable_const measurable_const
  have hmul_meas : Measurable (fun v : Fin n_z → ℝ => γ.mulVec v) := by
    refine measurable_pi_lambda _ fun i => ?_
    unfold Matrix.mulVec dotProduct
    exact Finset.measurable_sum Finset.univ fun k _ =>
      measurable_const.mul (measurable_pi_apply k)
  let j : Ω → Fin (nₓ + 1) := fun ω => j₀ (γ.mulVec (z ω))
  let b : Ω → ℝ := fun ω => b₀ (γ.mulVec (z ω))
  refine ⟨b, j, ?_, ?_, ?_⟩
  · exact (hb₀_meas.comp hmul_meas).comp (comap_measurable z)
  · exact (hj₀_meas.comp hmul_meas).comp (comap_measurable z)
  · intro ω
    set y : Fin (nₓ + 1) → ℝ := γ.mulVec (z ω)
    change (b₀ y = -1 ∨ b₀ y = 1) ∧ ‖y‖ = b₀ y * y (j₀ y)
    dsimp only [b₀]
    by_cases hnonneg : 0 ≤ y (j₀ y)
    · rw [if_pos hnonneg, one_mul]
      refine ⟨Or.inr rfl, ?_⟩
      rw [← hj₀_spec y, abs_of_nonneg hnonneg]
    · rw [if_neg hnonneg]
      refine ⟨Or.inl rfl, ?_⟩
      rw [← hj₀_spec y, abs_of_neg (not_le.mp hnonneg)]
      ring
