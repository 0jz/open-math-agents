import OMAStatements.S_mo_504020

open scoped ComplexOrder Matrix
open Matrix
namespace OMA.Mo504020

lemma mulStar (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp [Complex.mul_conj, Complex.sq_norm]

lemma sumStar (z : ℂ) : z + star z = ((2 * z.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [two_mul]

lemma lowerRe (z : ℂ) : -‖z‖ ≤ z.re := (abs_le.mp (Complex.abs_re_le_norm z)).1

lemma circleCriterion (a b c : ℂ) :
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ a + b * z + c * star z) ↔
      c = star b ∧ ((2 * ‖b‖ : ℝ) : ℂ) ≤ a := by
  constructor
  · intro h
    have h₁ := (Complex.le_def.mp (h 1 (by simp))).2
    have h₂ := (Complex.le_def.mp (h (-1) (by simp))).2
    have h₃ := (Complex.le_def.mp (h Complex.I (by simp))).2
    have h₄ := (Complex.le_def.mp (h (-Complex.I) (by simp))).2
    simp [Complex.add_im, Complex.mul_im] at h₁ h₂ h₃ h₄
    have ha : a.im = 0 := by linarith
    have hc : c = star b := by
      apply Complex.ext <;> simp <;> linarith
    refine ⟨hc, Complex.le_def.mpr ⟨?_, by simpa using ha.symm⟩⟩
    simp only [Complex.ofReal_re]
    by_cases hb : b = 0
    · simpa [hc, hb] using (Complex.le_def.mp (h 1 (by simp))).1
    · have hr : 0 < ‖b‖ := norm_pos_iff.mpr hb
      have hr' : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      let z : ℂ := -star b / (‖b‖ : ℂ)
      have hz : ‖z‖ = 1 := by simp [z, hr.ne']
      have hbz : b * z = -(‖b‖ : ℂ) := by
        dsimp only [z]
        rw [← mul_div_assoc, mul_neg, mulStar]
        apply (div_eq_iff hr').2
        push_cast
        ring
      have hcz : c * star z = -(‖b‖ : ℂ) := by
        rw [hc, mul_comm (star b), ← star_mul, hbz]
        simp
      have hp := (Complex.le_def.mp (h z hz)).1
      rw [hbz, hcz] at hp
      simp [Complex.add_re] at hp
      linarith
  · rintro ⟨rfl, ha⟩ z hz
    have hn : ‖b * z‖ = ‖b‖ := by rw [norm_mul, hz, mul_one]
    have hl := lowerRe (b * z)
    rw [hn] at hl
    rw [mul_comm (star b), ← star_mul, add_assoc, sumStar]
    have hap := Complex.le_def.mp ha
    simp only [Complex.ofReal_re, Complex.ofReal_im] at hap
    apply Complex.le_def.mpr
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, add_zero]
    exact ⟨by linarith [hap.1], hap.2⟩

lemma quadratic (a b : ℂ) (v : Fin 2 → ℂ) :
    star v ⬝ᵥ ((!![a, 2*b; 2*star b, a] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) =
      a * ((‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 : ℝ) : ℂ) + ((4 * (star (v 0) * b * v 1).re : ℝ) : ℂ) := by
  let x := v 0
  let y := v 1
  calc
    _ = a * (x * star x + y * star y) + 2 * (star x * b * y + star (star x * b * y)) := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_mul, x, y]
      ring
    _ = _ := by
      rw [mulStar x, mulStar y, sumStar, ← Complex.ofReal_add]
      push_cast
      ring

lemma matrixCriterion (a b c : ℂ) :
    (!![a, 2 * b; 2 * c, a] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef ↔
      c = star b ∧ ((2 * ‖b‖ : ℝ) : ℂ) ≤ a := by
  constructor
  · intro h
    have hba := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h.isHermitian.eq
    simp [Matrix.conjTranspose_apply, star_mul] at hba
    change star b * 2 = 2 * c at hba
    have hc : c = star b := by linear_combination -hba / 2
    subst c
    apply (circleCriterion a b (star b)).1
    intro z hz
    have hp := h.dotProduct_mulVec_nonneg ![1, z]
    rw [quadratic] at hp
    simp [hz] at hp
    rw [mul_comm (star b), ← star_mul, add_assoc, sumStar]
    obtain ⟨hr, hi⟩ := Complex.le_def.mp hp
    simp [Complex.add_re, Complex.mul_re] at hr
    simp [Complex.add_im, Complex.mul_im] at hi
    apply Complex.le_def.mpr
    simp [Complex.add_re, Complex.add_im, Complex.mul_re]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, ha⟩
    have ha' := Complex.le_def.mp ha
    simp only [Complex.ofReal_re, Complex.ofReal_im] at ha'
    have has : star a = a := by
      apply Complex.ext <;> simp [← ha'.2]
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, star_mul, has, mul_comm]
    · intro v
      rw [quadratic]
      set r := (star (v 0) * b * v 1).re
      have h₁ := lowerRe (star (v 0) * b * v 1)
      rw [norm_mul, norm_mul, norm_star] at h₁
      change -(‖v 0‖ * ‖b‖ * ‖v 1‖) ≤ r at h₁
      have h₂ := mul_le_mul_of_nonneg_right ha'.1 (show 0 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 by positivity)
      have h₃ := mul_nonneg (norm_nonneg b) (sq_nonneg (‖v 0‖ - ‖v 1‖))
      have hreal : 0 ≤ a.re * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) + 4 * r := by
        linear_combination 4 * h₁ + h₂ + 2 * h₃
      apply Complex.le_def.mpr
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
        ← ha'.2, mul_zero, zero_mul, sub_zero, add_zero, and_true]
      exact hreal

end OMA.Mo504020

theorem OMA.solution : type_of% @OMA.S_mo_504020.main := by
  intro a b c
  exact ⟨OMA.Mo504020.circleCriterion a b c, OMA.Mo504020.matrixCriterion a b c⟩
