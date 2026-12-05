import OMAStatements.S_mo_321065
import Mathlib

open Metric Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_321065.main := by
  intro H _ _ _ M _ _ n L hL hchart
  choose p v hp0 hpn hvd hv using hchart
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => p x '' ball 0 (1/16 : ℝ)) hpn
  obtain ⟨V, hVfin, hVmem⟩ : ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ ∀ k ∈ t, v k 0 ∈ V :=
    ⟨Submodule.span ℂ ((fun k => v k 0) '' (t : Set M)),
      FiniteDimensional.span_of_finite ℂ ((t.finite_toSet).image _),
      fun k hk => Submodule.subset_span ⟨k, hk, rfl⟩⟩
  have := hVfin
  obtain ⟨q, hqiff⟩ : ∃ q : H →L[ℂ] H, ∀ y, q y = 0 ↔ y ∈ V :=
    ⟨ContinuousLinearMap.id ℂ H - V.starProjection, fun y => by
      rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero, eq_comm,
        Submodule.starProjection_eq_self_iff]⟩
  have hcov : ∀ x : M, ∃ k ∈ t, ∃ z ∈ ball (0 : Fin n → ℂ) (1/16 : ℝ), p k z = x := by
    intro x
    have hx : x ∈ ⋃ k ∈ t, p k '' ball 0 (1/16 : ℝ) := by rw [ht]; trivial
    simp only [mem_iUnion, mem_image, exists_prop] at hx
    obtain ⟨k, hk, z, hz, rfl⟩ := hx
    exact ⟨k, hk, z, hz, rfl⟩
  have hline : ∀ (x : M) (u y : H), u ∈ L x → u ≠ 0 → y ∈ L x → ∃ c : ℂ, y = c • u := by
    intro x u y hu hu0 hy
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨u, hu⟩ : L x)
      (fun h => hu0 (congrArg Subtype.val h))).1 (hL x).1 ⟨y, hy⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  have hball : ball (0 : Fin n → ℂ) (1/16 : ℝ) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hvne : ∀ k z, z ∈ ball (0 : Fin n → ℂ) 1 → v k z ≠ 0 := by
    intro k z hz h0
    have h1 := (hv k z hz).2.1
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hq0 : ∀ k ∈ t, q (v k 0) = 0 := fun k hk => (hqiff _).2 (hVmem k hk)
  have step : ∀ B : ℝ,
      (∀ k ∈ t, ∀ z ∈ ball (0 : Fin n → ℂ) (1/16 : ℝ), ‖q (v k z)‖ ≤ B) →
      ∀ k ∈ t, ∀ z ∈ ball (0 : Fin n → ℂ) (1/16 : ℝ), ‖q (v k z)‖ ≤ B / 4 := by
    intro B hB k hk z hz
    have hmaps : MapsTo (fun y => q (v k y)) (ball 0 1)
        (closedBall ((fun y => q (v k y)) 0) (4 * B)) := by
      intro y hy
      obtain ⟨j, hj, z', hz', hpj⟩ := hcov (p k y)
      obtain ⟨c, hc⟩ := hline (p k y) (v j z') (v k y) (hpj ▸ (hv j z' (hball hz')).1)
        (hvne j z' (hball hz')) (hv k y hy).1
      have hcn : ‖c‖ ≤ 4 := by
        have h1 : ‖v k y‖ = ‖c‖ * ‖v j z'‖ := by rw [hc, norm_smul]
        have h2 := (hv k y hy).2.2
        have h3 := (hv j z' (hball hz')).2.1
        nlinarith [mul_nonneg (norm_nonneg c) (sub_nonneg.2 h3)]
      show q (v k y) ∈ closedBall (q (v k 0)) (4 * B)
      rw [hq0 k hk, mem_closedBall, dist_zero_right, hc, map_smul, norm_smul]
      have h4 := hB j hj z' hz'
      nlinarith [mul_nonneg (sub_nonneg.2 hcn) (norm_nonneg (q (v j z')))]
    have hd : DifferentiableOn ℂ (fun y => q (v k y)) (ball 0 1) :=
      q.differentiable.comp_differentiableOn (hvd k)
    have h5 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps (hball hz)
    simp only [hq0 k hk, dist_zero_right, div_one] at h5
    have hz' : ‖z‖ < 1/16 := by simpa using hz
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB k hk z hz)
    nlinarith [mul_nonneg hB0 (sub_nonneg.2 hz'.le)]
  have hall : ∀ m : ℕ, ∀ k ∈ t, ∀ z ∈ ball (0 : Fin n → ℂ) (1/16 : ℝ),
      ‖q (v k z)‖ ≤ ‖q‖ * 2 / 4 ^ m := by
    intro m
    induction m with
    | zero =>
      intro k hk z hz
      have h1 := q.le_opNorm (v k z)
      have h2 := (hv k z (hball hz)).2.2
      simp only [pow_zero, div_one]
      nlinarith [mul_nonneg (norm_nonneg q) (sub_nonneg.2 h2)]
    | succ m ih =>
      intro k hk z hz
      calc ‖q (v k z)‖ ≤ ‖q‖ * 2 / 4 ^ m / 4 := step _ ih k hk z hz
        _ = ‖q‖ * 2 / 4 ^ (m + 1) := by rw [pow_succ]; ring
  have hzero : ∀ k ∈ t, ∀ z ∈ ball (0 : Fin n → ℂ) (1/16 : ℝ), q (v k z) = 0 := by
    intro k hk z hz
    by_contra hne
    have hpos : 0 < ‖q (v k z)‖ := norm_pos_iff.2 hne
    have hN : (0 : ℝ) < ‖q‖ * 2 + 1 := by positivity
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hpos hN) (by norm_num : (1/4 : ℝ) < 1)
    have h1 := hall m k hk z hz
    have e1 : (1/4 : ℝ) ^ m * (‖q‖ * 2 + 1) < ‖q (v k z)‖ := (lt_div_iff₀ hN).1 hm
    have e2 : ‖q‖ * 2 / 4 ^ m = ‖q‖ * 2 * (1/4 : ℝ) ^ m := by rw [one_div_pow]; ring
    rw [e2] at h1
    have e3 : (0 : ℝ) < (1/4 : ℝ) ^ m := by positivity
    nlinarith
  refine ⟨V, hVfin, fun x y hy => ?_⟩
  obtain ⟨k, hk, z, hz, rfl⟩ := hcov x
  obtain ⟨c, rfl⟩ := hline (p k z) (v k z) y (hv k z (hball hz)).1 (hvne k z (hball hz)) hy
  exact V.smul_mem c ((hqiff _).1 (hzero k hk z hz))
