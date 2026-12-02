import OMAStatements.S_mo_468423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468423.main := by
  intro F G _ _ e hmul hinv
  have h0 : e 0 = 0 := by
    have := hmul 0 (e.symm 0)
    simpa using this
  have h1 : e 1 = 1 := by
    have := hinv 1
    rw [sub_self, h0] at this
    exact (sub_eq_zero.mp this.symm).symm
  have hne : ∀ x, x ≠ 0 → e x ≠ 0 := by
    intro x hx h
    exact hx (e.injective (h.trans h0.symm))
  have hinvx : ∀ x, x ≠ 0 → e x⁻¹ = (e x)⁻¹ := by
    intro x hx
    have := hmul x x⁻¹
    rw [mul_inv_cancel₀ hx, h1] at this
    exact (eq_inv_of_mul_eq_one_right this.symm)
  have hsub : ∀ x y, x ≠ 0 → e (x - y) = e x - e y := by
    intro x y hx
    have : x - y = x * (1 - x⁻¹ * y) := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
    rw [this, hmul, hinv, hmul, hinvx x hx, mul_sub, mul_one, ← mul_assoc,
      mul_inv_cancel₀ (hne x hx), one_mul]
  have hsq : ∀ (K : Type) [DivisionRing K] (u : K), u * u = 1 → u = 1 ∨ u = -1 := by
    intro K _ u hu
    have : (u - 1) * (u + 1) = 0 := by
      rw [sub_mul, mul_add, mul_add, hu]; noncomm_ring
    rcases mul_eq_zero.mp this with h | h
    · left; exact sub_eq_zero.mp h
    · right; exact eq_neg_of_add_eq_zero_left h
  have hm1 : e (-1) = -1 := by
    have hs : e (-1) * e (-1) = 1 := by rw [← hmul, neg_one_mul, neg_neg, h1]
    rcases hsq G _ hs with h | h
    · have hF : (-1 : F) = 1 := e.injective (h.trans h1.symm)
      have hu : e.symm (-1) * e.symm (-1) = 1 := by
        apply e.injective
        rw [hmul, Equiv.apply_symm_apply, neg_one_mul, neg_neg, h1]
      rcases hsq F _ hu with h' | h'
      · have h2 := congrArg e h'
        rw [Equiv.apply_symm_apply, h1] at h2
        rw [h, h2]
      · rw [hF] at h'
        have h2 := congrArg e h'
        rw [Equiv.apply_symm_apply, h1] at h2
        rw [h, h2]
    · exact h
  intro x y
  by_cases hx : x = 0
  · subst hx; rw [h0, zero_add, zero_add]
  · have : x + y = x - (-1 * y) := by rw [neg_one_mul, sub_neg_eq_add]
    rw [this, hsub _ _ hx, hmul, hm1, neg_one_mul, sub_neg_eq_add]
