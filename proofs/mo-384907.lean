import OMAStatements.S_mo_384907
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384907.main := by
  intro k _ _ G _ α hc _ a g ha x hx
  set y := g * a * g⁻¹ with hy
  set x' := g⁻¹ * x * g with hx'
  have hxa : x' * a = a * x' := by
    have : g * (x' * a) * g⁻¹ = g * (a * x') * g⁻¹ := by
      simp only [hx', ← mul_assoc, mul_inv_cancel, one_mul]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
      have := hx; simp only [hy, mul_assoc] at this; exact this
    simpa using this
  have hreg := ha x' hxa
  have hyg : y * g = g * a := by simp [hy]
  have hgx : g * x' = x * g := by simp [hx', ← mul_assoc]
  have e1 := hc x y g
  have e2 := hc x g a
  have e3 := hc g x' a
  have e4 := hc g a x'
  have e5 := hc y g x'
  have e6 := hc y x g
  rw [hyg] at e1 e5
  rw [hgx] at e3 e5
  rw [hxa] at e3
  have hxy : x * y = y * x := hx
  rw [hxy] at e1
  rw [hreg] at e3
  apply Units.ext
  have f1 := congrArg Units.val e1
  have f2 := congrArg Units.val e2
  have f3 := congrArg Units.val e3
  have f4 := congrArg Units.val e4
  have f5 := congrArg Units.val e5
  have f6 := congrArg Units.val e6
  simp only [Units.val_mul] at f1 f2 f3 f4 f5 f6
  have hB := (α (y * x) g).ne_zero
  have hH := (α g a).ne_zero
  have hM := (α y (x * g)).ne_zero
  have hL := (α (g * a) x').ne_zero
  have key : (α (y * x) g : k) * α g a * α y (x * g) * α (g * a) x' *
      ((α x y : k) - α y x) = 0 := by
    linear_combination (α g a * α y (x * g) * α (g * a) x' : k) * f1
      - (α y (x * g) * α (g * a) x' * α y g : k) * f2
      + (α y (x * g) * α x g * α (x * g) a : k) * f5
      + (α y (x * g) * α y (x * g) * α x g : k) * (f3 - f4)
      - (α y (x * g) * α g a * α (g * a) x' : k) * f6
  have := mul_ne_zero (mul_ne_zero (mul_ne_zero hB hH) hM) hL
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left this)
