import OMAStatements.S_mo_283945
import Mathlib

open Filter Topology Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_283945.main := by
  refine ⟨?_, ?_⟩
  · intro ι _ a b K hK z w
    have hroots : ∀ z : ℂ, (∏ i, (X - C (a i * z + b i))).roots
        = Finset.univ.val.map (fun i => a i * z + b i) := by
      intro z
      have h1 : (∏ i, (X - C (a i * z + b i)))
          = ((Finset.univ.val.map (fun i => a i * z + b i)).map (fun c => X - C c)).prod := by
        rw [Multiset.map_map]; rfl
      rw [h1, Polynomial.roots_multiset_prod_X_sub_C]
    beta_reduce
    rw [hroots z, hroots w, Multiset.rel_map]
    refine Multiset.rel_refl_of_refl_on fun i _ => ?_
    rw [dist_add_right, dist_eq_norm, ← mul_sub, norm_mul, dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (hK i) (norm_nonneg _)
  · intro P K hK0 hK1 hP hRC
    constructor
    · obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ u ∈ (P 0).roots, ‖u‖ ≤ M := by
        refine ⟨((P 0).roots.map (fun u => ‖u‖)).sum, fun u hu => ?_⟩
        refine Multiset.single_le_sum (fun x hx => ?_) _ (Multiset.mem_map_of_mem _ hu)
        obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx
        exact norm_nonneg y
      refine ⟨M / (1 - K), fun z hz u hu => ?_⟩
      obtain ⟨u₀, hu₀, hd⟩ := Multiset.exists_mem_of_rel_of_mem (hRC z 0) hu
      have h1 : ‖u‖ ≤ ‖u₀‖ + dist u u₀ := by
        rw [dist_eq_norm]
        calc ‖u‖ = ‖u₀ + (u - u₀)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      have h2 : M < (1 - K) * ‖z‖ := by
        have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 1 - K)).1 hz
        linarith
      rw [dist_zero_right] at hd
      have h3 := hM u₀ hu₀
      nlinarith [h1, h2, hd, h3]
    · intro w hw z
      have hstep : ∀ y : ℂ, ∃ u ∈ (P y).roots, dist w u ≤ K * dist w y := by
        intro y
        exact Multiset.exists_mem_of_rel_of_mem (hRC w y) ((Polynomial.mem_roots (hP w)).2 hw)
      choose g hg1 hg2 using hstep
      refine ⟨fun n => g^[n] z, rfl, fun n => ?_, ?_⟩
      · beta_reduce
        rw [Function.iterate_succ_apply']
        exact hg1 _
      · have hb : ∀ n, dist (g^[n] z) w ≤ K ^ n * dist w z := by
          intro n
          induction n with
          | zero => simp [dist_comm]
          | succ n ih =>
            rw [Function.iterate_succ_apply', dist_comm]
            calc dist w (g (g^[n] z)) ≤ K * dist w (g^[n] z) := hg2 _
              _ ≤ K * (K ^ n * dist w z) := by
                  rw [dist_comm w]; exact mul_le_mul_of_nonneg_left ih hK0
              _ = K ^ (n + 1) * dist w z := by ring
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun n => dist_nonneg) hb ?_
        have h4 := (tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK1).mul_const (dist w z)
        simpa using h4
