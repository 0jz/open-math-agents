import OMAStatements.S_mo_495855

open OMA.S_mo_495855

theorem OMA.solution : type_of% @OMA.S_mo_495855.main := by
  intro n F G x₀ hG hG0
  have hcomp : ∀ (x : ℝ → V n), Solves F x₀ x →
      ∀ t : ℝ, HasDerivAt (fun s => G (x s)) (fderiv ℝ G (x t) (F (x t))) t := by
    intro x hx t
    exact (hG (x t)).hasFDerivAt.comp_hasDerivAt t (hx.2 t)
  constructor
  · rintro ⟨x, hx⟩ ⟨C, hC0, hC⟩
    refine ⟨x, hx, ?_⟩
    let g : ℝ → ℝ := fun t => G (x t)
    have hg0 : g 0 = 0 := by simp [g, hx.1, hG0]
    have hg : ∀ t : ℝ, HasDerivAt g (fderiv ℝ G (x t) (F (x t))) t := hcomp x hx
    have hbound : ∀ t : ℝ, |g t * fderiv ℝ G (x t) (F (x t))| ≤ C * (g t) ^ 2 := by
      intro t
      have h1 : |fderiv ℝ G (x t) (F (x t))| ≤ C * |g t| := by
        simpa [g, Real.norm_eq_abs] using hC (x t)
      calc
        |g t * fderiv ℝ G (x t) (F (x t))| = |g t| * |fderiv ℝ G (x t) (F (x t))| := abs_mul _ _
        _ ≤ |g t| * (C * |g t|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = C * (|g t| * |g t|) := by ring
        _ = C * (g t) ^ 2 := by rw [← sq, sq_abs]
    have hphi1_deriv : ∀ t : ℝ,
        HasDerivAt (fun s => (g s) ^ 2 * Real.exp (-2 * C * s))
          (2 * Real.exp (-2 * C * t) * (g t * fderiv ℝ G (x t) (F (x t)) - C * (g t) ^ 2)) t := by
      intro t
      have hsq : HasDerivAt (fun s => (g s) ^ 2) (2 * g t * fderiv ℝ G (x t) (F (x t))) t :=
        ((hg t).pow 2).congr_deriv (by ring)
      have hexp : HasDerivAt (fun s => Real.exp (-2 * C * s))
          ((-2 * C) * Real.exp (-2 * C * t)) t := by
        have hlin : HasDerivAt (fun s : ℝ => -2 * C * s) (-2 * C) t := by
          simpa using (hasDerivAt_id t).const_mul (-2 * C)
        exact hlin.exp.congr_deriv (by ring)
      exact (hsq.mul hexp).congr_deriv (by ring)
    have hphi1_anti : Antitone (fun s => (g s) ^ 2 * Real.exp (-2 * C * s)) := by
      refine antitone_of_deriv_nonpos (fun t => (hphi1_deriv t).differentiableAt) ?_
      intro t
      rw [(hphi1_deriv t).deriv]
      have hle : g t * fderiv ℝ G (x t) (F (x t)) - C * (g t) ^ 2 ≤ 0 := by
        linarith [(abs_le.mp (hbound t)).2]
      have hexp_pos : 0 ≤ 2 * Real.exp (-2 * C * t) := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hexp_pos hle
    have hphi2_deriv : ∀ t : ℝ,
        HasDerivAt (fun s => (g s) ^ 2 * Real.exp (2 * C * s))
          (2 * Real.exp (2 * C * t) * (g t * fderiv ℝ G (x t) (F (x t)) + C * (g t) ^ 2)) t := by
      intro t
      have hsq : HasDerivAt (fun s => (g s) ^ 2) (2 * g t * fderiv ℝ G (x t) (F (x t))) t :=
        ((hg t).pow 2).congr_deriv (by ring)
      have hexp : HasDerivAt (fun s => Real.exp (2 * C * s))
          ((2 * C) * Real.exp (2 * C * t)) t := by
        have hlin : HasDerivAt (fun s : ℝ => 2 * C * s) (2 * C) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * C)
        exact hlin.exp.congr_deriv (by ring)
      exact (hsq.mul hexp).congr_deriv (by ring)
    have hphi2_mono : Monotone (fun s => (g s) ^ 2 * Real.exp (2 * C * s)) := by
      refine monotone_of_deriv_nonneg (fun t => (hphi2_deriv t).differentiableAt) ?_
      intro t
      rw [(hphi2_deriv t).deriv]
      have hge : 0 ≤ g t * fderiv ℝ G (x t) (F (x t)) + C * (g t) ^ 2 := by
        linarith [(abs_le.mp (hbound t)).1]
      have hexp_pos : 0 ≤ 2 * Real.exp (2 * C * t) := by positivity
      exact mul_nonneg hexp_pos hge
    intro t
    rcases le_total 0 t with ht | ht
    · have hle : (g t) ^ 2 * Real.exp (-2 * C * t) ≤ 0 := by
        simpa [hg0] using hphi1_anti ht
      have hsq0 : (g t) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hle (Real.exp_pos _)
      have hsqeq : (g t) ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsqeq
    · have hle : (g t) ^ 2 * Real.exp (2 * C * t) ≤ 0 := by
        simpa [hg0] using hphi2_mono ht
      have hsq0 : (g t) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hle (Real.exp_pos _)
      have hsqeq : (g t) ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsqeq
  · rintro hne ⟨x, hx, hzero⟩
    have hd1 : HasDerivAt (fun s => G (x s)) (fderiv ℝ G x₀ (F x₀)) 0 := by
      simpa [hx.1] using hcomp x hx 0
    have hd2 : HasDerivAt (fun s => G (x s)) 0 0 := by
      have hfun : (fun s => G (x s)) = fun _ => (0 : ℝ) := funext hzero
      rw [hfun]
      exact hasDerivAt_const 0 (0 : ℝ)
    exact hne (hd1.unique hd2)
