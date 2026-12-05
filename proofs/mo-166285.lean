import OMAStatements.S_mo_166285

open Filter Finset
open scoped Topology BigOperators
open OMA.S_mo_166285

namespace OMA.MO166285

lemma radius_spec (a : ℕ → ℝ) (n k : ℕ) (hk : n < k) :
    |a k| * (2 * (radius a n : ℝ)) ^ k ≤ 1 := by
  classical
  let s := (range (n + 1)).filter fun (r : ℕ) =>
    ∀ j > n, |a j| * (2 * (r : ℝ)) ^ j ≤ 1
  have hz : 0 ∈ s := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ n), ?_⟩
    intro j hj
    have hj0 : j ≠ 0 := by omega
    simp [hj0]
  have hs : s.Nonempty := ⟨0, hz⟩
  have hm : s.sup id ∈ s := by
    rw [← sup'_eq_sup hs id]
    exact max'_mem s hs
  change |a k| * (2 * (↑(s.sup id) : ℝ)) ^ k ≤ 1
  exact (mem_filter.mp hm).2 k hk

lemma radius_atTop (a : ℕ → ℝ) (ha : ∀ x : ℝ, Summable fun k => a k * x ^ k) :
    Tendsto (radius a) atTop atTop := by
  classical
  refine tendsto_atTop.2 fun r => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 (ha (2 * (r : ℝ))).tendsto_atTop_zero 1 zero_lt_one)
  refine eventually_atTop.2 ⟨max N r, fun n hn => ?_⟩
  unfold radius
  refine le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩)
  intro k hk
  have h := hN k (by omega)
  have hpow : 0 ≤ (2 * (r : ℝ)) ^ k := by positivity
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hpow] at h
  exact h.le

lemma tail_bound (a : ℕ → ℝ) (n : ℕ) (ha : ∀ x : ℝ, Summable fun k => a k * x ^ k) :
    ‖(∑' k, a k * (radius a n : ℝ) ^ k) - approximation a n‖ ≤ (1/2 : ℝ) ^ n := by
  let r : ℝ := radius a n
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hterm (k : ℕ) (hk : n < k) : ‖a k * r ^ k‖ ≤ (1/2 : ℝ) ^ k := by
    have he : r ^ k = (2 * r) ^ k * (1/2 : ℝ) ^ k := by rw [← mul_pow]; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr _), he, ← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (radius_spec a n k hk)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) k)
  change ‖(∑' k, a k * r ^ k) - ∑ k ∈ range (n + 1), a k * r ^ k‖ ≤ _
  rw [← (ha r).sum_add_tsum_nat_add (n + 1), add_sub_cancel_left]
  have hg : HasSum (fun i : ℕ => (1/2 : ℝ) ^ (i + (n+1))) ((1/2 : ℝ) ^ n) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) < 1)).mul_right ((1/2 : ℝ) ^ (n+1))
    have he : (1 - (1/2 : ℝ))⁻¹ * (1/2 : ℝ) ^ (n + 1) = (1/2 : ℝ) ^ n := by
      rw [pow_succ]
      ring
    rw [he] at h
    simpa only [pow_add] using h
  exact tsum_of_norm_bounded hg (fun i => hterm (i + (n + 1)) (by omega))

end OMA.MO166285

theorem OMA.solution : type_of% @OMA.S_mo_166285.main := by
  intro a L ha hL
  have hr : Tendsto (fun n : ℕ => (radius a n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (OMA.MO166285.radius_atTop a ha)
  have ht : Tendsto (fun n : ℕ => (∑' k, a k * (radius a n : ℝ) ^ k) - approximation a n)
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => OMA.MO166285.tail_bound a n ha)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using (hL.comp hr).sub ht
