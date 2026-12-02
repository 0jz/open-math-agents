import OMAStatements.S_arxiv_2202_13259
import Mathlib

open scoped Matrix
open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_13259.main := by
  intro V W _ _ _ _ _ _ k hV hW
  obtain ⟨U, u, hu⟩ := hV
  obtain ⟨T, t, ht⟩ := hW
  refine ⟨fun i => kroneckerMap (· * ·) (U i) (T i), ?_, ?_⟩
  · intro i
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul]
    have h₁ : U i * (U i)ᴴ = 1 := mem_unitaryGroup_iff.mp (u i)
    have h₂ : T i * (T i)ᴴ = 1 := mem_unitaryGroup_iff.mp (t i)
    rw [h₁, h₂, one_kronecker_one]
  · intro i j hij ⟨a,b⟩ ⟨c,d⟩
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, kronecker_apply, norm_mul, hu i j hij, ht i j hij, Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (by positivity)]
    simp [div_eq_inv_mul, mul_comm]
