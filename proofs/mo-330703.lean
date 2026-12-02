import OMAStatements.S_mo_330703

open OMA.S_mo_330703

theorem OMA.solution : type_of% @OMA.S_mo_330703.main := by
  intro m n Y z
  let C : Set (V n) := {x | ∀ i, 0 ≤ Y i x}
  have hC_closed : IsClosed C := by
    have h_eq : C = ⋂ i : Fin m, (Y i) ⁻¹' Set.Ici 0 := by
      ext x
      simp [C]
    rw [h_eq]
    exact isClosed_iInter fun i => isClosed_Ici.preimage (Y i).continuous
  let K : Set (V n) := C ∩ Metric.closedBall z (dist z 0)
  have h0K : (0 : V n) ∈ K := by
    refine ⟨fun i => by simp, ?_⟩
    rw [Metric.mem_closedBall, dist_comm]
  have hK_compact : IsCompact K :=
    (isCompact_closedBall z (dist z 0)).inter_left hC_closed
  have h_cont : ContinuousOn (fun x : V n => dist z x) K :=
    (continuous_const.dist continuous_id).continuousOn
  obtain ⟨x_star, hx_mem, hx_min⟩ := hK_compact.exists_isMinOn ⟨0, h0K⟩ h_cont
  have hx_feas : ∀ i, 0 ≤ Y i x_star := hx_mem.1
  have hx_glob : ∀ x : V n, (∀ i, 0 ≤ Y i x) → dist z x_star ≤ dist z x := by
    intro x hx
    by_cases hle : dist x z ≤ dist z 0
    · exact hx_min ⟨hx, hle⟩
    · have h0 := hx_min h0K
      rw [dist_comm] at hle
      exact le_trans h0 (le_of_not_ge hle)
  let s : Finset (Fin m) := Finset.univ.filter fun i => Y i x_star = 0
  refine ⟨s, ?_⟩
  let W : Submodule ℝ (V n) := ⨅ i : s, (Y i).ker
  have hx_W : x_star ∈ W := by
    rw [Submodule.mem_iInf]
    rintro ⟨i, hi⟩
    rw [Finset.mem_filter] at hi
    exact hi.2
  have h_orth : ∀ v ∈ W, @inner ℝ (V n) _ (z - x_star) v = 0 := by
    intro v hv
    have hv_ker : ∀ i ∈ s, Y i v = 0 := by
      intro i hi
      rw [Submodule.mem_iInf] at hv
      exact hv ⟨i, hi⟩
    have h_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| ≤ ε → ∀ i, 0 ≤ Y i (x_star + t • v) := by
      let S_pos := Finset.univ.filter fun i => i ∉ s
      by_cases hne : S_pos.Nonempty
      · let f : Fin m → ℝ := fun i => Y i x_star / (|Y i v| + 1)
        obtain ⟨i0, hi0, hmin⟩ := S_pos.exists_min_image f hne
        have hi0_ns : i0 ∉ s := (Finset.mem_filter.mp hi0).2
        have hY_pos : 0 < Y i0 x_star := by
          have hge := hx_feas i0
          have hne0 : Y i0 x_star ≠ 0 := by
            intro h0
            apply hi0_ns
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
          exact lt_of_le_of_ne hge (Ne.symm hne0)
        refine ⟨f i0, div_pos hY_pos (by positivity), ?_⟩
        intro t ht i
        by_cases his : i ∈ s
        · rw [map_add, map_smul, smul_eq_mul, hv_ker i his, mul_zero, add_zero]
          exact hx_feas i
        · have hi_mem : i ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩
          have hfi : f i0 ≤ f i := hmin i hi_mem
          have ht_le : |t| ≤ Y i x_star / (|Y i v| + 1) := le_trans ht hfi
          have h1 : |t| * |Y i v| ≤ Y i x_star := by
            have hpos : 0 < |Y i v| + 1 := by positivity
            have h2 : |t| * (|Y i v| + 1) ≤ Y i x_star := (le_div_iff₀ hpos).mp ht_le
            nlinarith [abs_nonneg t]
          have h2 : -(t * Y i v) ≤ Y i x_star := by
            have := neg_le_abs (t * Y i v)
            rw [abs_mul] at this
            exact le_trans this h1
          rw [map_add, map_smul, smul_eq_mul]
          linarith
      · refine ⟨1, one_pos, ?_⟩
        intro t _ i
        have his : i ∈ s := by
          by_contra hns
          exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hns⟩⟩
        rw [map_add, map_smul, smul_eq_mul, hv_ker i his, mul_zero, add_zero]
        exact hx_feas i
    obtain ⟨ε, hε, h_feas_t⟩ := h_eps
    by_contra hne0
    let a : ℝ := @inner ℝ (V n) _ (z - x_star) v
    have ha_ne : a ≠ 0 := hne0
    let δ : ℝ := min ε (|a| / (‖v‖ ^ 2 + 1))
    have hδ_pos : 0 < δ := lt_min hε (div_pos (abs_pos.mpr ha_ne) (by positivity))
    let t : ℝ := if 0 < a then δ else -δ
    have ht_abs : |t| ≤ ε := by
      dsimp [t]
      split_ifs <;> simp [abs_of_pos hδ_pos, δ]
    have h_dist := hx_glob (x_star + t • v) (h_feas_t t ht_abs)
    have h_sq : ‖z - x_star‖ ^ 2 ≤ ‖z - (x_star + t • v)‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact sq_le_sq' (by linarith [dist_nonneg (x := z) (y := x_star), dist_nonneg (x := z) (y := x_star + t • v)]) h_dist
    have h_expand : ‖z - (x_star + t • v)‖ ^ 2 = ‖z - x_star‖ ^ 2 - 2 * t * a + t ^ 2 * ‖v‖ ^ 2 := by
      rw [show z - (x_star + t • v) = (z - x_star) - t • v by abel]
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp [a]
      ring
    rw [h_expand] at h_sq
    have h_ineq : 2 * t * a ≤ t ^ 2 * ‖v‖ ^ 2 := by linarith
    have h_ta : t * a = δ * |a| := by
      dsimp [t]
      split_ifs with hpos
      · rw [abs_of_pos hpos]
      · have hneg : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha_ne
        rw [abs_of_neg hneg]; ring
    have ht_sq : t ^ 2 = δ ^ 2 := by
      dsimp [t]
      split_ifs <;> ring
    rw [show 2 * t * a = 2 * (t * a) by ring, h_ta, ht_sq] at h_ineq
    have hδ_le : δ ≤ |a| / (‖v‖ ^ 2 + 1) := min_le_right _ _
    have hδ_mul : δ * (‖v‖ ^ 2 + 1) ≤ |a| := (le_div_iff₀ (by positivity)).mp hδ_le
    nlinarith [sq_nonneg ‖v‖]
  have hx_proj : x_star = W.starProjection z := by
    have hp_mem : W.starProjection z ∈ W := W.starProjection_apply_mem z
    have h_sub : x_star - W.starProjection z ∈ W := W.sub_mem hx_W hp_mem
    have h1 : @inner ℝ (V n) _ (z - x_star) (x_star - W.starProjection z) = 0 := h_orth _ h_sub
    have h2 : @inner ℝ (V n) _ (z - W.starProjection z) (x_star - W.starProjection z) = 0 :=
      Submodule.starProjection_inner_eq_zero z (x_star - W.starProjection z) h_sub
    have h3 : @inner ℝ (V n) _ (x_star - W.starProjection z) (x_star - W.starProjection z) = 0 := by
      have h_eq : x_star - W.starProjection z = (z - W.starProjection z) - (z - x_star) := by abel
      nth_rw 1 [h_eq]
      rw [inner_sub_left, h2, h1, sub_zero]
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h3
    exact h3
  have h_cand : candidate Y z s = x_star := hx_proj.symm
  rw [h_cand]
  exact ⟨hx_feas, hx_glob⟩
