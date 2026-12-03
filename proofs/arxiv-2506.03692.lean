import OMAStatements.S_arxiv_2506_03692
import Mathlib
open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03692.main := by
  intro ι _ _ T a b₀ b₁ c₀ c₁ A₀ A₁ h₀ h₁ hf
  subst A₀
  subst A₁
  let M := (T : Matrix ι ι ℝ)
  let I := (↑T⁻¹ : Matrix ι ι ℝ)
  let d := I *ᵥ b₁
  let e := I *ᵥ b₀
  have lin (b x : ι → ℝ) : b ⬝ᵥ x = (I *ᵥ b) ⬝ᵥ (Mᵀ *ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec]
    simp [M,I]
  have quad (x v : ι → ℝ) : x ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ x) ⬝ᵥ v := by rw [dotProduct_mulVec, mulVec_transpose]
  have eq1 (x : ι → ℝ) : x ⬝ᵥ ((M * Mᵀ) *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = (Mᵀ *ᵥ x + d) ⬝ᵥ (Mᵀ *ᵥ x + d) - (d ⬝ᵥ d - c₁) := by
    rw [← mulVec_mulVec, quad, lin b₁ x]
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm (Mᵀ *ᵥ x) d]
    dsimp only [d]
    ring
  have li : Function.LeftInverse (fun x : ι → ℝ => Iᵀ *ᵥ x) (fun x => Mᵀ *ᵥ x) := by
    intro x
    simp [mulVec_mulVec, ← transpose_mul, M,I]
  have ri : Function.RightInverse (fun x : ι → ℝ => Iᵀ *ᵥ x) (fun x => Mᵀ *ᵥ x) := by
    intro x
    simp [mulVec_mulVec, ← transpose_mul, M,I]
  refine ⟨(Equiv.addRight d).bijective.comp ⟨li.injective, ri.surjective⟩, ?_, ?_⟩
  · obtain ⟨x,hx⟩ := hf
    have h := eq1 x
    change x ⬝ᵥ ((M * Mᵀ) *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = 0 at hx
    change 0 ≤ d ⬝ᵥ d - c₁
    have hn : 0 ≤ (Mᵀ *ᵥ x + d) ⬝ᵥ (Mᵀ *ᵥ x + d) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  · intro x
    refine ⟨eq1 x, ?_⟩
    let z := Mᵀ *ᵥ x
    let D := diagonal a
    change x ⬝ᵥ ((M * D * Mᵀ) *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ = (z+d) ⬝ᵥ (D *ᵥ (z+d)) - 2 * ((D *ᵥ d - e) ⬝ᵥ (z+d)) + (d ⬝ᵥ (D *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀)
    rw [← mulVec_mulVec, ← mulVec_mulVec, quad, lin b₀ x]
    change z ⬝ᵥ (D *ᵥ z) + 2 * (e ⬝ᵥ z) + c₀ = _
    simp only [mulVec_add, add_dotProduct, sub_dotProduct, dotProduct_add]
    have hs (u v : ι → ℝ) : u ⬝ᵥ (D *ᵥ v) = (D *ᵥ u) ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← mulVec_transpose]; simp [D]
    rw [hs z d, dotProduct_comm (D *ᵥ z) d, hs d z, hs d d]
    ring
