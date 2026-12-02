import OMAStatements.S_mo_253322
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253322.main := by
  constructor
  · intro E _ _ h hdiff hpos
    constructor
    · intro hzero
      have hf0 : ∀ z : E, fderiv ℝ h z = 0 := by
        intro z
        ext v
        have hre := congrArg Complex.re (hzero z v)
        simp only [OMA.S_mo_253322.chernForm, Complex.sub_re, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, Complex.mul_re, Complex.ofReal_im,
          zero_mul, mul_zero, sub_zero, Complex.zero_re] at hre
        have hden : 2 * h z ≠ 0 := by linarith [hpos z]
        exact (div_eq_zero_iff.mp hre).resolve_right hden
      refine ⟨h 0, fun z => ?_⟩
      exact is_const_of_fderiv_eq_zero hdiff hf0 z 0
    · rintro ⟨c, hc⟩ z v
      have hfun : h = fun _ => c := funext hc
      rw [hfun]
      simp [OMA.S_mo_253322.chernForm]
  · set h : ℂ → ℝ := fun z => 1 + z.re ^ 2
    refine ⟨h, ?_, ?_, 1, 1, ?_⟩
    · have hre : ContDiff ℝ 1 Complex.reCLM := Complex.reCLM.contDiff
      exact contDiff_const.add (hre.pow 2)
    · intro z
      dsimp [h]
      positivity
    · have hd : HasFDerivAt h ((2 : ℝ) • Complex.reCLM) (1 : ℂ) := by
        have h1 : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM (1 : ℂ) :=
          Complex.reCLM.hasFDerivAt
        have h2 : HasFDerivAt (fun z : ℂ => z.re ^ 2) ((2 : ℝ) • Complex.reCLM) (1 : ℂ) := by
          have hp := h1.pow 2
          simpa [smul_smul] using hp
        have h3 : HasFDerivAt h (0 + (2 : ℝ) • Complex.reCLM) (1 : ℂ) :=
          (hasFDerivAt_const (1 : ℝ) (1 : ℂ)).add h2
        rwa [zero_add] at h3
      intro hzero
      have hre := congrArg Complex.re hzero
      simp only [OMA.S_mo_253322.chernForm, hd.fderiv, ContinuousLinearMap.coe_smul',
        Pi.smul_apply, Complex.reCLM_apply, Complex.one_re, smul_eq_mul, Complex.sub_re,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero, Complex.zero_re, h] at hre
      norm_num at hre
