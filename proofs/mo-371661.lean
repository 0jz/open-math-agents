import OMAStatements.S_mo_371661
import Mathlib

open OMA.S_mo_371661

theorem OMA.ultra371661 {K ι : Type*} [NormedField K] [IsUltrametricDist K] (T : ι → K)
    (hsum : HasSum T 0) (i0 : ι) (h0 : T i0 ≠ 0) :
    ∃ i k, i ≠ k ∧ ‖T i‖ = ‖T k‖ ∧ 0 < ‖T i‖ ∧ ∀ t, ‖T t‖ ≤ ‖T i‖ := by
  classical
  have htend : Filter.Tendsto T Filter.cofinite (nhds 0) := hsum.summable.tendsto_cofinite_zero
  have h0pos : 0 < ‖T i0‖ := norm_pos_iff.mpr h0
  have hfin : {i | ‖T i0‖ ≤ ‖T i‖}.Finite := by
    have h1 := htend (Metric.ball_mem_nhds 0 h0pos)
    rw [Filter.mem_map, Filter.mem_cofinite] at h1
    apply h1.subset
    intro i hi
    simp only [Set.mem_compl_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right, not_lt]
    exact hi
  obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image hfin.toFinset (fun i => ‖T i‖)
    ⟨i0, by simp⟩
  have hi_ge : ‖T i0‖ ≤ ‖T i‖ := by simpa using hi_mem
  have hmax : ∀ t, ‖T t‖ ≤ ‖T i‖ := by
    intro t
    by_cases ht : ‖T i0‖ ≤ ‖T t‖
    · exact hi_max t (by simpa using ht)
    · linarith
  have hipos : 0 < ‖T i‖ := lt_of_lt_of_le h0pos hi_ge
  by_contra hcon
  have hlt : ∀ k, k ≠ i → ‖T k‖ < ‖T i‖ := by
    intro k hk
    apply lt_of_le_of_ne (hmax k)
    intro e
    exact hcon ⟨i, k, hk.symm, e.symm, hipos, hmax⟩
  have hU := hsum.update i (0 : K)
  have hUt : Filter.Tendsto (fun s : Finset ι => ∑ k ∈ s, Function.update T i 0 k) Filter.atTop
      (nhds (0 - T i + 0)) := hU
  have hconst : ∀ s : Finset ι, ‖(∑ k ∈ s, Function.update T i 0 k) + T i‖ = ‖T i‖ := by
    intro s
    have hs : ‖∑ k ∈ s, Function.update T i 0 k‖ < ‖T i‖ := by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simpa using hipos
      · obtain ⟨m, hm, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
          (Function.update T i 0)
        apply lt_of_le_of_lt hle
        by_cases hmi : m = i
        · rw [hmi, Function.update_self, norm_zero]
          exact hipos
        · rw [Function.update_of_ne hmi]
          exact hlt m hmi
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt hs)]
    exact max_eq_right hs.le
  have hlim : Filter.Tendsto (fun s : Finset ι => ‖(∑ k ∈ s, Function.update T i 0 k) + T i‖)
      Filter.atTop (nhds ‖(0 - T i + 0) + T i‖) :=
    (hUt.add tendsto_const_nhds).norm
  simp only [hconst] at hlim
  have h9 := tendsto_nhds_unique hlim tendsto_const_nhds
  have e : (0 - T i + 0) + T i = 0 := by ring
  rw [e, norm_zero] at h9
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_371661.main := by
  intro K _ _ n hn a x hex hx hsum
  obtain ⟨i0, hi0⟩ := hex
  have hprod : ∀ t : Index n, (∏ j, x j ^ t j) ≠ 0 := fun t =>
    Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hx j))
  have hTne : ∀ t, a t ≠ 0 → a t * ∏ j, x j ^ t j ≠ 0 := fun t ht => mul_ne_zero ht (hprod t)
  have hlevel : ∀ t, a t ≠ 0 →
      level (height ∘ x) (liftPt a t) = -Real.log ‖a t * ∏ j, x j ^ t j‖ := by
    intro t ht
    have h1 : ‖a t * ∏ j, x j ^ t j‖ = ‖a t‖ * ∏ j, ‖x j‖ ^ t j := by
      simp only [norm_mul, norm_prod, norm_pow]
    have h2 : (∏ j, ‖x j‖ ^ t j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (hx j)))
    rw [h1, Real.log_mul (norm_ne_zero_iff.mpr ht) h2,
      Real.log_prod (fun j _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (hx j)))]
    simp only [level, liftPt, height, Function.comp_apply, Real.log_pow]
    rw [neg_add, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨i, k, hik, hnorm, hpos, hmax⟩ :=
    OMA.ultra371661 (fun t => a t * ∏ j, x j ^ t j) hsum i0 (hTne i0 hi0)
  have hai : a i ≠ 0 := by
    intro h
    simp [h] at hpos
  have hak : a k ≠ 0 := by
    intro h
    rw [hnorm] at hpos
    simp [h] at hpos
  refine ⟨i, k, hik, hai, hak, ?_, ?_⟩
  · rw [hlevel i hai, hlevel k hak, hnorm]
  · intro t ht
    rw [hlevel i hai, hlevel t ht]
    exact neg_le_neg (Real.log_le_log (norm_pos_iff.mpr (hTne t ht)) (hmax t))
