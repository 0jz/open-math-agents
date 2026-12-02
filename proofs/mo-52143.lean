import OMAStatements.S_mo_52143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_52143.main := by
  intro d₁ d₂ c h1 h2
  have hs : (d₁ + d₂) ≠ 0 := by positivity
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x y => ⟨?_, ?_, ?_⟩, fun x y hxy => ?_⟩
  · have h : HasDerivAt (fun t : ℝ => c * (t ^ 2 + y ^ 2 - 1) / (2 * (d₁ + d₂)))
        (c * (2 * x + 0 - 0) / (2 * (d₁ + d₂))) x := by
      have h0 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact (((h0.add_const (y ^ 2)).sub_const 1).const_mul c).div_const _ |>.congr_deriv (by ring)
    convert h using 1
    field_simp; ring
  · have h : HasDerivAt (fun t : ℝ => c * (x ^ 2 + t ^ 2 - 1) / (2 * (d₁ + d₂)))
        (c * (2 * y) / (2 * (d₁ + d₂))) y := by
      have h0 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      exact (((h0.const_add (x ^ 2)).sub_const 1).const_mul c).div_const _
    convert h using 1
    field_simp
  · field_simp
  · have h : HasDerivAt (fun t : ℝ => c * t / (d₁ + d₂)) (c * 1 / (d₁ + d₂)) x :=
      ((hasDerivAt_id x).const_mul c).div_const (d₁ + d₂)
    simpa using h
  · have h : HasDerivAt (fun t : ℝ => c * t / (d₁ + d₂)) (c * 1 / (d₁ + d₂)) y :=
      ((hasDerivAt_id y).const_mul c).div_const (d₁ + d₂)
    simpa using h
  · show c * (x ^ 2 + y ^ 2 - 1) / (2 * (d₁ + d₂)) = 0
    rw [hxy]; simp
