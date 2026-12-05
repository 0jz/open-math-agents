import OMAStatements.S_mo_21598

namespace OMA.S_mo_21598

lemma complex_norm_coords (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma uc_coords (z : UnitCircle) : z.val.re ^ 2 + z.val.im ^ 2 = 1 := by
  have h := complex_norm_coords z.val
  rw [z.property, one_pow] at h
  exact h.symm

lemma uc_radius_nonneg (z : UnitCircle) : 0 ≤ 1 + z.val.re := by
  have h := Complex.abs_re_le_norm z.val
  rw [z.property] at h
  linarith only [(abs_le.mp h).1]

abbrev TorusPair := UnitCircle × UnitCircle

lemma horn_radius (p : TorusPair) : ‖((1 + p.1.val.re : ℝ) : ℂ) * p.2.val‖ =
    1 + p.1.val.re := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (uc_radius_nonneg p.1),
    p.2.property, mul_one]

noncomputable def hornMap (p : TorusPair) : Horn := by
  refine ⟨(((1 + p.1.val.re : ℝ) : ℂ) * p.2.val, p.1.val.im), ?_⟩
  change (‖((1 + p.1.val.re : ℝ) : ℂ) * p.2.val‖ - 1) ^ 2 + p.1.val.im ^ 2 = 1
  rw [horn_radius]
  nlinarith only [uc_coords p.1]

lemma hornMap_respects (p q : TorusPair) (h : collapse p q) : hornMap p = hornMap q := by
  change p.1 = q.1 ∧ (p.1.val.re = -1 ∨ p.2 = q.2) at h
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  rcases h with ⟨h, k⟩
  change a = c at h
  subst c
  rcases k with k | k
  · change a.val.re = -1 at k
    apply Subtype.ext
    change (((1 + a.val.re : ℝ) : ℂ) * b.val, a.val.im) =
      (((1 + a.val.re : ℝ) : ℂ) * d.val, a.val.im)
    simp [k]
  · change b = d at k
    subst d
    rfl

lemma hornMap_fibers (p q : TorusPair) (h : hornMap p = hornMap q) : collapse p q := by
  change p.1 = q.1 ∧ (p.1.val.re = -1 ∨ p.2 = q.2)
  have hr := congrArg (fun t : Horn => ‖t.val.1‖) h
  change ‖((1 + p.1.val.re : ℝ) : ℂ) * p.2.val‖ =
    ‖((1 + q.1.val.re : ℝ) : ℂ) * q.2.val‖ at hr
  rw [horn_radius p, horn_radius q] at hr
  have hre : p.1.val.re = q.1.val.re := by linarith only [hr]
  have him : p.1.val.im = q.1.val.im := congrArg (fun t : Horn => t.val.2) h
  refine ⟨Subtype.ext (Complex.ext hre him), ?_⟩
  by_cases hz : p.1.val.re = -1
  · exact Or.inl hz
  · right
    have hn : (1 + p.1.val.re : ℝ) ≠ 0 := by
      intro he
      apply hz
      linarith only [he]
    have hc : ((1 + p.1.val.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    have hmul := congrArg (fun t : Horn => t.val.1) h
    change ((1 + p.1.val.re : ℝ) : ℂ) * p.2.val =
      ((1 + q.1.val.re : ℝ) : ℂ) * q.2.val at hmul
    rw [← hre] at hmul
    exact Subtype.ext (mul_left_cancel₀ hc hmul)

lemma hornMap_surj : Function.Surjective hornMap := by
  intro q
  rcases q with ⟨⟨w, t⟩, h⟩
  change (‖w‖ - 1) ^ 2 + t ^ 2 = 1 at h
  let z : ℂ := ⟨‖w‖ - 1, t⟩
  have hz : ‖z‖ = 1 := by
    have hz2 := complex_norm_coords z
    change ‖z‖ ^ 2 = (‖w‖ - 1) ^ 2 + t ^ 2 at hz2
    rw [h] at hz2
    nlinarith only [hz2, norm_nonneg z]
  let a : UnitCircle := ⟨z, hz⟩
  have ha : 1 + a.val.re = ‖w‖ := by
    change 1 + (‖w‖ - 1) = ‖w‖
    ring
  by_cases hw : ‖w‖ = 0
  · let b : UnitCircle := ⟨1, norm_one⟩
    refine ⟨(a, b), Subtype.ext ?_⟩
    change (((1 + a.val.re : ℝ) : ℂ) * b.val, t) = (w, t)
    rw [ha, hw]
    simp [norm_eq_zero.mp hw]
  · let b : UnitCircle := ⟨w / (‖w‖ : ℂ), by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w),
        div_self hw]⟩
    refine ⟨(a, b), Subtype.ext ?_⟩
    change (((1 + a.val.re : ℝ) : ℂ) * (w / (‖w‖ : ℂ)), t) = (w, t)
    rw [ha, mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw)]

lemma hornMap_cont : Continuous hornMap := by
  apply Continuous.subtype_mk
  change Continuous (fun p : TorusPair => (((1 + p.1.val.re : ℝ) : ℂ) * p.2.val, p.1.val.im))
  fun_prop

noncomputable def hornLift : Quotient collapse → Horn := Quotient.lift hornMap hornMap_respects

lemma hornLift_bij : Function.Bijective hornLift := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro p q h
    exact Quotient.sound (hornMap_fibers p q h)
  · intro q
    obtain ⟨p, hp⟩ := hornMap_surj q
    exact ⟨Quotient.mk _ p, hp⟩

end OMA.S_mo_21598

open OMA.S_mo_21598

theorem OMA.solution : type_of% @OMA.S_mo_21598.main := by
  letI : CompactSpace UnitCircle := by
    have h : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere _ _
    have he : Metric.sphere (0 : ℂ) 1 = {z : ℂ | ‖z‖ = 1} := by
      ext z
      simp [Metric.mem_sphere, dist_zero_right]
    rw [he] at h
    exact isCompact_iff_compactSpace.mp h
  let e := Equiv.ofBijective hornLift hornLift_bij
  have hc : Continuous e := hornMap_cont.quotient_lift hornMap_respects
  exact ⟨hc.homeoOfEquivCompactToT2⟩
