import OMAStatements.S_mo_236813
import Mathlib

lemma deriv_formula (n : ℕ) (x : ℝ) (hx : 0 < x) :
    deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) x = ((n : ℝ) - 1) / x - 1 := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hmul := hlog.const_mul ((n : ℝ) - 1)
  have hlin : HasDerivAt (fun E : ℝ => E) 1 x := hasDerivAt_id' x
  have h := hmul.sub hlin
  simpa only [Pi.sub_def, div_eq_mul_inv] using h.deriv

 theorem OMA.solution : type_of% @OMA.S_mo_236813.main := by
  intro n ε hn hε
  let x : ℝ := (n : ℝ) * ε
  have hx : 0 < x := by dsimp [x]; positivity
  have hder : deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) x =
      -((n : ℝ) - 1) / x ^ 2 := by
    have hevent : (fun y : ℝ => deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) y) =ᶠ[nhds x]
        (fun y : ℝ => ((n : ℝ) - 1) / y - 1) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact deriv_formula n y hy
    have hfun : HasDerivAt (fun y : ℝ => ((n : ℝ) - 1) / y - 1) (-((n : ℝ) - 1) / x^2) x := by
      have hq := (hasDerivAt_const x ((n : ℝ) - 1)).div (hasDerivAt_id' x) hx.ne'
      simpa [Pi.sub_def, Pi.div_def] using hq.sub (hasDerivAt_const x 1)
    rw [hevent.deriv_eq]
    exact hfun.deriv
  constructor
  · simpa [x] using hder
  · rw [hder]
    rw [abs_of_nonpos]
    · field_simp
      nlinarith
    · apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg x)
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
