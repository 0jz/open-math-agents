import OMAStatements.S_mo_277371
import Mathlib

theorem OMA.dsq_aux (u v : ℂ) : dist u v ^ 2 = (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 := by
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]

theorem OMA.flow_isom_aux (t : ℝ) : Isometry (OMA.S_mo_277371.flow t) := by
  refine Isometry.of_dist_eq (fun x y => ?_)
  show dist (x.val + (t : ℂ) * Complex.I) (y.val + (t : ℂ) * Complex.I) = dist x.val y.val
  exact dist_add_right _ _ _

noncomputable def OMA.flowEquiv (t : ℝ) : OMA.S_mo_277371.H ≃ᵢ OMA.S_mo_277371.H :=
  IsometryEquiv.mk' (OMA.S_mo_277371.flow t) (OMA.S_mo_277371.flow (-t))
    (fun x => by
      apply Subtype.ext
      show x.val + ((-t : ℝ) : ℂ) * Complex.I + (t : ℂ) * Complex.I = x.val
      push_cast
      ring)
    (OMA.flow_isom_aux t)

theorem OMA.re_le_aux (f : OMA.S_mo_277371.H ≃ᵢ OMA.S_mo_277371.H) (z : OMA.S_mo_277371.H) :
    z.val.re ≤ (f z).val.re := by
  by_contra hlt
  push_neg at hlt
  have hr : 0 < (f z).val.re := (f z).property
  obtain ⟨w₁, hw1re, hw1im⟩ : ∃ w₁ : OMA.S_mo_277371.H,
      w₁.val.re = 2 * (f z).val.re ∧ w₁.val.im = (f z).val.im :=
    ⟨⟨⟨2 * (f z).val.re, (f z).val.im⟩, by
      show 0 < 2 * (f z).val.re
      linarith⟩, rfl, rfl⟩
  obtain ⟨z₁, hz1⟩ := f.surjective w₁
  have e1 := f.dist_eq z z₁
  rw [hz1, Subtype.dist_eq, Subtype.dist_eq] at e1
  have e1' := congrArg (fun x : ℝ => x ^ 2) e1
  simp only [OMA.dsq_aux, hw1re, hw1im] at e1'
  have h3 : z₁.val.re - z.val.re ≤ (f z).val.re :=
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (z.val.im - z₁.val.im)]) hr.le).2
  obtain ⟨z₂, hz2re, hz2im⟩ : ∃ z₂ : OMA.S_mo_277371.H,
      z₂.val.re = 2 * z.val.re - z₁.val.re ∧ z₂.val.im = 2 * z.val.im - z₁.val.im :=
    ⟨⟨⟨2 * z.val.re - z₁.val.re, 2 * z.val.im - z₁.val.im⟩, by
      show 0 < 2 * z.val.re - z₁.val.re
      linarith⟩, rfl, rfl⟩
  have hc : 0 < (f z₂).val.re := (f z₂).property
  have e2 := f.dist_eq z z₂
  rw [Subtype.dist_eq, Subtype.dist_eq] at e2
  have e2' := congrArg (fun x : ℝ => x ^ 2) e2
  simp only [OMA.dsq_aux, hz2re, hz2im] at e2'
  have e3 := f.dist_eq z₁ z₂
  rw [hz1, Subtype.dist_eq, Subtype.dist_eq] at e3
  have e3' := congrArg (fun x : ℝ => x ^ 2) e3
  simp only [OMA.dsq_aux, hz2re, hz2im, hw1re, hw1im] at e3'
  nlinarith [mul_pos hr hc]

theorem OMA.solution : type_of% @OMA.S_mo_277371.main := by
  have h4 : ∀ z w : OMA.S_mo_277371.H,
      (∃ f : OMA.S_mo_277371.H ≃ᵢ OMA.S_mo_277371.H, f z = w) → z.val.re = w.val.re := by
    rintro z w ⟨f, rfl⟩
    have h1 := OMA.re_le_aux f z
    have h2 := OMA.re_le_aux f.symm (f z)
    rw [f.symm_apply_apply] at h2
    exact le_antisymm h1 h2
  refine ⟨OMA.flow_isom_aux, ?_, ?_, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    show z.val + ((0 : ℝ) : ℂ) * Complex.I = z.val
    simp
  · intro s t z
    apply Subtype.ext
    show z.val + ((s + t : ℝ) : ℂ) * Complex.I =
      z.val + (t : ℂ) * Complex.I + (s : ℂ) * Complex.I
    push_cast
    ring
  · intro z w
    refine ⟨h4 z w, fun h => ?_⟩
    refine ⟨OMA.flowEquiv (w.val.im - z.val.im), Subtype.ext (Complex.ext ?_ ?_)⟩
    · show (z.val + ((w.val.im - z.val.im : ℝ) : ℂ) * Complex.I).re = w.val.re
      simp [h]
    · show (z.val + ((w.val.im - z.val.im : ℝ) : ℂ) * Complex.I).im = w.val.im
      simp
  · intro z
    have hz := z.property
    refine ⟨⟨z.val + 1, by
      show 0 < (z.val + 1).re
      simp
      linarith⟩, by simp, ?_⟩
    intro hf
    have h5 := h4 _ _ hf
    simp at h5
