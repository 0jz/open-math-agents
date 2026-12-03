import OMAStatements.S_mo_260997
import Mathlib

open scoped Kronecker Matrix
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_260997.main := by
  intro G I J K _ _ _ _ _ _ _ _ ρ τ υ
  classical
  let D := fun g : G => (ρ g ⊗ₖ τ g) ⊗ₖ υ g
  let c := (Fintype.card G : ℂ)⁻¹
  let P := c • ∑ g, D g
  have hm (g h : G) : D g * D h = D (g*h) := by
    simp [D, map_mul, Matrix.mul_kronecker_mul]
  have hl (g : G) : D g * P = P := by
    simp only [P, Matrix.mul_smul, Matrix.mul_sum, hm]
    rw [← Equiv.sum_comp (Equiv.mulLeft g) D]; rfl
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hf (v : (I × J) × K → ℂ) (hv : ∀ g, D g *ᵥ v = v) : P *ᵥ v = v := by
    simp [P, Matrix.smul_mulVec, Matrix.sum_mulVec, hv, c, nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hc]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨w, rfl⟩ g
      change D g *ᵥ (P *ᵥ w) = _
      rw [Matrix.mulVec_mulVec, hl]
    · intro hv
      exact ⟨v, hf v hv⟩
  · have hs : (∑ a, D a) * P = (Fintype.card G : ℂ) • P := by
      rw [Matrix.sum_mul]
      simp [hl, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [show P * P = c • ((∑ a, D a) * P) by simp [P, Matrix.smul_mul]]
    rw [hs]
    simp [c, hc]
  · intro h k
    simp [P, D, c, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_sum, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, map_mul]
