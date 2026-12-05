import OMAStatements.S_mo_155867
import Mathlib

open OMA.S_mo_155867 in
theorem OMA.peak_nonneg (l : List E) (x : E) : 0 ≤ peak l x := by
  induction l with
  | nil => exact le_refl _
  | cons a l ih =>
    have h : peak (a :: l) x = max |inner ℝ a x| (peak l x) := rfl
    rw [h]
    exact le_max_of_le_right ih

open OMA.S_mo_155867 in
theorem OMA.peak_le (l : List E) (x : E) (c : ℝ) (hc : 0 ≤ c) :
    peak l x ≤ c ↔ ∀ u ∈ l, |inner ℝ u x| ≤ c := by
  induction l with
  | nil => simpa [peak] using hc
  | cons a l ih =>
    have h : peak (a :: l) x = max |inner ℝ a x| (peak l x) := rfl
    rw [h, max_le_iff, ih]
    simp

open OMA.S_mo_155867 in
theorem OMA.solution : type_of% @OMA.S_mo_155867.main := by
  intro p k Q r hr
  constructor
  · intro h x
    have key : ∀ c : ℝ, 0 < c → (p x ≤ c ↔ peak (normals k) (Q x) / r ≤ c) := by
      intro c hc
      have h1 := h (c⁻¹ • x)
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)] at h1
      rw [div_le_iff₀ hr, OMA.peak_le _ _ _ (by positivity)]
      have h2 : c⁻¹ * p x ≤ 1 ↔ p x ≤ c := by rw [inv_mul_le_iff₀ hc, mul_one]
      rw [← h2, h1]
      refine forall₂_congr (fun u hu => ?_)
      rw [map_smul, inner_smul_right, abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc]
    have hq : 0 ≤ peak (normals k) (Q x) / r := div_nonneg (OMA.peak_nonneg _ _) hr.le
    apply le_antisymm
    · apply le_of_forall_gt_imp_ge_of_dense
      intro c hc
      exact (key c (lt_of_le_of_lt hq hc)).2 hc.le
    · apply le_of_forall_gt_imp_ge_of_dense
      intro c hc
      exact (key c (lt_of_le_of_lt (apply_nonneg p x) hc)).1 hc.le
  · intro h x
    rw [h x, div_le_one hr, OMA.peak_le _ _ _ hr.le]
