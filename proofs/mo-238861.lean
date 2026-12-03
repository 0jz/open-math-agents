import OMAStatements.S_mo_238861
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_238861.main := by
  intro f g a hf hg
  constructor
  · intro x y
    have h : y - x = -(x - y) := by ring
    rw [h, div_neg]
    ring
  · have hfd : HasDerivAt f (deriv f a) a := hf.hasDerivAt
    have hgd : HasDerivAt g (deriv g a) a := hg.hasDerivAt
    have hft : Tendsto (fun x => (f x - f a) / (x - a)) (𝓝[≠] a) (𝓝 (deriv f a)) := by
      convert hfd.tendsto_slope using 1
      · ext b
        simp [slope, smul_eq_mul, div_eq_mul_inv]
        ring
    have hgt : Tendsto (fun x => (g x - g a) / (x - a)) (𝓝[≠] a) (𝓝 (deriv g a)) := by
      convert hgd.tendsto_slope using 1
      · ext b
        simp [slope, smul_eq_mul, div_eq_mul_inv]
        ring
    have h1 := hft.mul_const (g a)
    have h2 := hgt.mul_const (f a)
    have hs := h1.sub h2
    convert hs using 1
    · ext x
      simp only [div_eq_mul_inv]
      ring
    · ring
