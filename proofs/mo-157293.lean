import OMAStatements.S_mo_157293
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_157293.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ _ _ _ μ _ q hq h0 hmul
    have hne : ∀ x, q x ≠ 0 := by
      intro x hx
      have h1 : q (x + -x) = q x * q (-x) := hmul x (-x)
      rw [add_neg_cancel, h0, hx, zero_mul] at h1
      exact one_ne_zero h1
    have hint : ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
        MeasureTheory.Integrable (fun x => f x * q (-x)) μ := by
      intro f hf hcf
      have hc : Continuous (fun x => f x * q (-x)) := hf.mul (hq.comp continuous_neg)
      have hs : HasCompactSupport (fun x => f x * q (-x)) :=
        hcf.mul_right (f' := fun x => q (-x))
      exact hc.integrable_of_hasCompactSupport hs
    refine ⟨hne, hint, ?_, ?_⟩
    · intro f g hf hcf hg hcg a b
      unfold OMA.S_mo_157293.laplace
      have e : ∀ x, (a * f x + b * g x) * q (-x) =
          a * (f x * q (-x)) + b * (g x * q (-x)) := by
        intro x
        ring
      simp only [e]
      rw [MeasureTheory.integral_add ((hint f hf hcf).const_mul a) ((hint g hg hcg).const_mul b),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    · intro hn f
      unfold OMA.S_mo_157293.laplace
      have e : ∀ x, q (-x) = star (q x) := by
        intro x
        have h1 : q x * q (-x) = 1 := by rw [← hmul, add_neg_cancel, h0]
        have h2 : q x * star (q x) = 1 := by
          have h3 := RCLike.mul_conj (q x)
          rw [starRingEnd_apply, hn x] at h3
          simpa using h3
        exact mul_left_cancel₀ (hne x) (h1.trans h2.symm)
      simp only [e]
  · intro n z
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold OMA.S_mo_157293.weight
      fun_prop
    · simp [OMA.S_mo_157293.weight]
    · intro x y
      simp only [OMA.S_mo_157293.weight]
      rw [← Complex.exp_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.add_apply, Complex.ofReal_add]
      ring
    · intro f
      simp only [OMA.S_mo_157293.laplace, OMA.S_mo_157293.weight, Pi.neg_apply,
        Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib]
  · intro s f
    simp only [OMA.S_mo_157293.laplace, Complex.ofReal_neg, mul_neg]
