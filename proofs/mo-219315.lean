import OMAStatements.S_mo_219315
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_219315.main := by
  intro k n hk hn w hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hw
    exact zero_ne_one hw
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  let θ : ℕ → ℝ := fun j => (2 * j + 1) * Real.pi / (2 * k)
  let c : ℕ → ℝ := fun j => Real.cos (θ j)
  let r : ℕ → ℝ := fun j => (1 + c j) ^ ((n:ℝ)⁻¹)
  let z : ℕ → ℂ := fun j => (r j : ℂ) * w
  have hθ0 : ∀ j, 0 < θ j := by
    intro j; simp only [θ]; have := Real.pi_pos; positivity
  have hθπ : ∀ j ∈ Finset.range k, θ j < Real.pi := by
    intro j hj
    simp only [Finset.mem_range] at hj
    simp only [θ]
    have hj' : (2 * (j:ℝ) + 1) < 2 * k := by
      have : (j:ℝ) + 1 ≤ k := by exact_mod_cast hj
      linarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hc : ∀ j ∈ Finset.range k, 0 < 1 + c j := by
    intro j hj
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (hθ0 j).le le_rfl (hθπ j hj)
    simp only [c]; rw [Real.cos_pi] at this; linarith
  have hr : ∀ j ∈ Finset.range k, 0 < r j := fun j hj => Real.rpow_pos_of_pos (hc j hj) _
  have hrn : ∀ j ∈ Finset.range k, r j ^ n = 1 + c j := fun j hj =>
    Real.rpow_inv_natCast_pow (hc j hj).le (by omega)
  have hinj : Set.InjOn z (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    simp only [z] at hij
    have h1 : (r i : ℂ) = r j := mul_right_cancel₀ hw0 hij
    have h2 : r i = r j := by exact_mod_cast h1
    have h3 : c i = c j := by
      have : r i ^ n = r j ^ n := by rw [h2]
      rw [hrn i hi, hrn j hj] at this
      linarith
    have h4 : θ i = θ j := by
      apply Real.injOn_cos ⟨(hθ0 i).le, (hθπ i hi).le⟩ ⟨(hθ0 j).le, (hθπ j hj).le⟩ h3
    simp only [θ] at h4
    have hpi := Real.pi_pos
    have h5 : (2 * (i:ℝ) + 1) = 2 * j + 1 := by
      have hk0 : (2 * (k:ℝ)) ≠ 0 := by positivity
      have := congrArg (· * (2 * (k:ℝ)) / Real.pi) h4
      rw [div_mul_cancel₀ _ hk0, div_mul_cancel₀ _ hk0, mul_div_assoc, mul_div_assoc,
        div_self hpi.ne', mul_one, mul_one] at this
      exact this
    have : (i:ℝ) = j := by linarith
    exact_mod_cast this
  refine ⟨(Finset.range k).image z, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    refine ⟨?_, r j, hr j hj, rfl⟩
    rw [eval_comp]
    have hzn : eval (z j) (X ^ n - 1 : ℂ[X]) = Complex.cos (θ j : ℂ) := by
      simp only [eval_sub, eval_pow, eval_X, eval_one, z, mul_pow, hw, mul_one]
      rw [← Complex.ofReal_pow, hrn j hj]
      simp only [c, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_cos]
      ring
    rw [hzn, Polynomial.Chebyshev.T_complex_cos, Complex.cos_eq_zero_iff]
    refine ⟨j, ?_⟩
    simp only [θ]
    push_cast
    have : (k:ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp
