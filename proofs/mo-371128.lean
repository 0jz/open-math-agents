import OMAStatements.S_mo_371128
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371128.main := by
  intro V _ _ G ω J
  have hG : ∀ x y : V × V, G x y = inner ℝ x.1 y.1 + inner ℝ x.2 y.2 := fun _ _ => rfl
  have hω : ∀ x y : V × V, ω x y = inner ℝ x.1 y.2 - inner ℝ x.2 y.1 := fun _ _ => rfl
  have hJ : ∀ x : V × V, J x = (-x.2, x.1) := fun _ => rfl
  have key : ∀ g y : V × V, ω (-J g) y = G g y := by
    intro g y
    rw [hω, hG, hJ]
    simp only [Prod.neg_mk, neg_neg, inner_neg_left]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hJ, hJ]
    ext <;> simp
  · intro x y
    rw [hω, hG, hJ]
    simp only [inner_neg_left]
    ring
  · intro x y
    exact (key x y).symm
  · intro x y
    rw [hG, hG, hJ, hJ]
    simp only [inner_neg_left, inner_neg_right, neg_neg]
    ring
  · intro α g hα
    refine ⟨fun y => by rw [hα, key], fun X hX => ?_⟩
    have h1 := hX (0, X.1 - g.2)
    have h2 := hX (X.2 + g.1, 0)
    rw [hα, hω, hG] at h1 h2
    simp only [inner_zero_right, sub_zero, zero_add, zero_sub, add_zero] at h1 h2
    have e1 : X.1 - g.2 = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left]
      linarith
    have e2 : X.2 + g.1 = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ), inner_add_left]
      linarith
    rw [hJ]
    ext
    · simpa using sub_eq_zero.mp e1
    · simpa using eq_neg_of_add_eq_zero_left e2
