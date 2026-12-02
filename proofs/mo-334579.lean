import OMAStatements.S_mo_334579
import Mathlib

namespace OMA.W259
open OMA.S_mo_334579

theorem key (a0 a1 b0 b1 c0 c1 : E) (t s u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v ≤ 1) :
    ‖triangle a0 a1 b0 b1 c0 c1 t u v - triangle a0 a1 b0 b1 c0 c1 s u v‖
      ≤ |t - s| * budget a0 a1 b0 b1 c0 c1 := by
  have h : triangle a0 a1 b0 b1 c0 c1 t u v - triangle a0 a1 b0 b1 c0 c1 s u v
      = (t-s) • ((1-u-v) • (a1-a0) + u • (b1-b0) + v • (c1-c0)) := by
    simp only [triangle, move]; module
  rw [h, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold budget
  have h1 := mul_le_of_le_one_left (norm_nonneg (a1-a0)) (by linarith : 1-u-v ≤ 1)
  have h2 := mul_le_of_le_one_left (norm_nonneg (b1-b0)) (by linarith : u ≤ 1)
  have h3 := mul_le_of_le_one_left (norm_nonneg (c1-c0)) (by linarith : v ≤ 1)
  calc ‖(1-u-v) • (a1-a0) + u • (b1-b0) + v • (c1-c0)‖
      ≤ ‖(1-u-v) • (a1-a0)‖ + ‖u • (b1-b0)‖ + ‖v • (c1-c0)‖ := norm_add₃_le
    _ ≤ _ := by
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ 1-u-v),
        Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
      linarith

theorem aux : type_of% @OMA.S_mo_334579.main := by
  intro a0 a1 b0 b1 c0 c1 N hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have first : ∀ (t u v : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ u → 0 ≤ v → u+v ≤ 1 →
      ‖triangle a0 a1 b0 b1 c0 c1 t u v‖ = 1 →
      ∃ k : ℕ, k ≤ N ∧ |(k:ℝ)/(N:ℝ)-t| ≤ 1/(N:ℝ) ∧
        residual a0 a1 b0 b1 c0 c1 ((k:ℝ)/(N:ℝ)) u v ≤ budget a0 a1 b0 b1 c0 c1 /(N:ℝ) := by
    intro t u v ht0 ht1 hu hv huv hc
    have h1 : (⌊t*N⌋₊ : ℝ) ≤ t * N := Nat.floor_le (by positivity)
    have h2 : t * N < ⌊t*N⌋₊ + 1 := Nat.lt_floor_add_one _
    have habs : |(⌊t*N⌋₊:ℝ)/N - t| ≤ 1/N := by
      have e : (⌊t*N⌋₊:ℝ)/N - t = ((⌊t*N⌋₊:ℝ) - t*N)/N := by field_simp
      rw [e, abs_div, abs_of_pos hN', div_le_div_iff_of_pos_right hN', abs_le]
      constructor <;> linarith
    refine ⟨⌊t * N⌋₊, ?_, habs, ?_⟩
    · have h3 : t * N ≤ N := by nlinarith
      exact_mod_cast h1.trans h3
    · have hb : 0 ≤ budget a0 a1 b0 b1 c0 c1 := by unfold budget; positivity
      unfold OMA.S_mo_334579.residual
      rw [← hc]
      calc |‖triangle a0 a1 b0 b1 c0 c1 ((⌊t*N⌋₊:ℝ)/N) u v‖ - ‖triangle a0 a1 b0 b1 c0 c1 t u v‖|
          ≤ ‖triangle a0 a1 b0 b1 c0 c1 ((⌊t*N⌋₊:ℝ)/N) u v - triangle a0 a1 b0 b1 c0 c1 t u v‖ :=
            abs_norm_sub_norm_le _ _
        _ ≤ |(⌊t*N⌋₊:ℝ)/N - t| * budget a0 a1 b0 b1 c0 c1 := key _ _ _ _ _ _ _ _ _ _ hu hv huv
        _ ≤ 1/N * budget a0 a1 b0 b1 c0 c1 := mul_le_mul_of_nonneg_right habs hb
        _ = _ := by ring
  refine ⟨first, ?_⟩
  rintro h ⟨t, u, v, ht0, ht1, hu, hv, huv, hc⟩
  obtain ⟨k, hk, _, hr⟩ := first t u v ht0 ht1 hu hv huv hc
  exact absurd hr (not_le.mpr (h k hk u v hu hv huv))

end OMA.W259

theorem OMA.solution : type_of% @OMA.S_mo_334579.main := OMA.W259.aux
