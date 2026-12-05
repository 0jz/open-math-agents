import OMAStatements.S_mo_384717
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384717.main := by
  intro n f p d c hd hc hf hsum hlow hhigh
  have hcont : Continuous f := hf.continuous
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ k ∈ Finset.range d, ‖p k‖ := ⟨_, rfl⟩
  have key : ∀ x : OMA.S_mo_384717.Domain n, 1 ≤ ‖x‖ → B / c ≤ ‖x‖ → c * ‖x‖ - B ≤ f x := by
    intro x h1 h2
    have hs : ∑ k ∈ Finset.range (d + 1), p k (fun _ => x) ≤ f x :=
      sum_le_hasSum _ (fun k hk => hhigh k
        (by have := Finset.mem_range.not.mp hk; omega) x) (hsum x)
    rw [Finset.sum_range_succ] at hs
    have hterm : ∀ k ∈ Finset.range d, -(‖p k‖ * ‖x‖ ^ (d - 1)) ≤ p k (fun _ => x) := by
      intro k hk
      have h3 : ‖p k (fun _ => x)‖ ≤ ‖p k‖ * ‖x‖ ^ k := by
        have := (p k).le_opNorm (fun _ => x)
        simpa using this
      have h4 : ‖x‖ ^ k ≤ ‖x‖ ^ (d - 1) :=
        pow_le_pow_right₀ h1 (by have := Finset.mem_range.mp hk; omega)
      have h5 : ‖p k‖ * ‖x‖ ^ k ≤ ‖p k‖ * ‖x‖ ^ (d - 1) :=
        mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
      have h6 := neg_abs_le (p k (fun _ => x))
      rw [← Real.norm_eq_abs] at h6
      linarith
    have hsumlow : -(B * ‖x‖ ^ (d - 1)) ≤ ∑ k ∈ Finset.range d, p k (fun _ => x) := by
      rw [hB, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hterm
    have hpd := hlow x
    have hpow : ‖x‖ ^ d = ‖x‖ ^ (d - 1) * ‖x‖ := by
      rw [← pow_succ]
      congr 1
      omega
    have hge1 : 1 ≤ ‖x‖ ^ (d - 1) := one_le_pow₀ h1
    have h7 : 0 ≤ c * ‖x‖ - B := by
      have := (div_le_iff₀ hc).mp h2
      linarith
    have h8 : (c * ‖x‖ - B) * 1 ≤ (c * ‖x‖ - B) * ‖x‖ ^ (d - 1) :=
      mul_le_mul_of_nonneg_left hge1 h7
    rw [hpow] at hpd
    nlinarith [hs, hsumlow, hpd, h8]
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hcont, fun K hK => ?_⟩
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hK.isBounded
  refine IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : OMA.S_mo_384717.Domain n) (max (max 1 (B / c)) ((M + B) / c)))
    (hK.isClosed.preimage hcont) ?_
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push_neg at hlt
  have h1 : 1 ≤ ‖x‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlt.le
  have h2 : B / c ≤ ‖x‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlt.le
  have h3 : (M + B) / c < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hlt
  have h4 := key x h1 h2
  have h5 : f x ≤ M := by
    have h := hM hx
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have h6 : M + B < ‖x‖ * c := (div_lt_iff₀ hc).mp h3
  linarith
