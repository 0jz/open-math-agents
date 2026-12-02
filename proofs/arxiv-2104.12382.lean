import OMAStatements.S_arxiv_2104_12382

/-!
# Disproof of `arxiv-2104.12382` (Nonrigidity of flat ribbons)

Disproves `OMA.S_arxiv_2104_12382.main` (`Determination`) by exhibiting two distinct flat,
embedded, nonplanar ribbons of the same width `w = 1/2` and the same orthogonal ruling angle
`α(t) = π/2` along the circular center curve `γ(t) = (cos t, sin t, 0)` on `[0, 1]`:

- `r₀(t) = (0, 0, 1/2)` traces a vertical circular cylinder (`x² + y² = 1`);
- `r₁(t) = (3/10 · cos t, 3/10 · sin t, 4/10)` traces a right circular cone containing
  `(13/10, 0, 4/10)`, which does not lie on the cylinder.
-/

namespace OMA.D_arxiv_2104_12382

open Set OMA.S_arxiv_2104_12382

private noncomputable def γ (t : ℝ) : Point := fun i =>
  match i with
  | ⟨0, _⟩ => Real.cos t
  | ⟨1, _⟩ => Real.sin t
  | ⟨2, _⟩ => 0

private noncomputable def γ' (t : ℝ) : Point := fun i =>
  match i with
  | ⟨0, _⟩ => -Real.sin t
  | ⟨1, _⟩ => Real.cos t
  | ⟨2, _⟩ => 0

private noncomputable def r₀ (_t : ℝ) : Point := fun i =>
  match i with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => (1 / 2 : ℝ)

private noncomputable def r₁ (t : ℝ) : Point := fun i =>
  match i with
  | ⟨0, _⟩ => (3 / 10 : ℝ) * Real.cos t
  | ⟨1, _⟩ => (3 / 10 : ℝ) * Real.sin t
  | ⟨2, _⟩ => (4 / 10 : ℝ)

private noncomputable def r₁' (t : ℝ) : Point := fun i =>
  match i with
  | ⟨0, _⟩ => (3 / 10 : ℝ) * (-Real.sin t)
  | ⟨1, _⟩ => (3 / 10 : ℝ) * Real.cos t
  | ⟨2, _⟩ => 0

private lemma contDiff_γ : ContDiff ℝ ⊤ γ := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_const

private lemma contDiff_r₀ : ContDiff ℝ ⊤ r₀ := contDiff_const

private lemma contDiff_r₁ : ContDiff ℝ ⊤ r₁ := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const.mul Real.contDiff_cos
  · exact contDiff_const.mul Real.contDiff_sin
  · exact contDiff_const

private lemma hasDerivAt_γ (t : ℝ) : HasDerivAt γ (γ' t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const t (0 : ℝ)

private lemma deriv_γ (t : ℝ) : deriv γ t = γ' t := (hasDerivAt_γ t).deriv

private lemma deriv_r₀ (t : ℝ) : deriv r₀ t = 0 := by
  exact (hasDerivAt_const t (r₀ 0)).deriv

private lemma hasDerivAt_r₁ (t : ℝ) : HasDerivAt r₁ (r₁' t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_cos t).const_mul (3 / 10 : ℝ)
  · exact (Real.hasDerivAt_sin t).const_mul (3 / 10 : ℝ)
  · exact hasDerivAt_const t (4 / 10 : ℝ)

private lemma deriv_r₁ (t : ℝ) : deriv r₁ t = r₁' t := (hasDerivAt_r₁ t).deriv

private lemma dot_γ'_γ' (t : ℝ) : dot (γ' t) (γ' t) = 1 := by
  unfold dot
  rw [Fin.sum_univ_three]
  dsimp only [γ', Fin.isValue]
  have h := Real.sin_sq_add_cos_sq t
  nlinarith

private lemma deriv_γ_ne_zero (t : ℝ) : deriv γ t ≠ 0 := by
  intro h
  have h1 := dot_γ'_γ' t
  rw [← deriv_γ t, h] at h1
  unfold dot at h1
  simp at h1

private lemma dot_γ'_r₀ (t : ℝ) : dot (γ' t) (r₀ t) = 0 := by
  unfold dot
  rw [Fin.sum_univ_three]
  dsimp only [γ', r₀, Fin.isValue]
  ring

private lemma dot_r₀_r₀ (t : ℝ) : dot (r₀ t) (r₀ t) = (1 / 2 : ℝ) ^ 2 := by
  unfold dot
  rw [Fin.sum_univ_three]
  dsimp only [r₀, Fin.isValue]
  ring

private lemma dot_γ'_r₁ (t : ℝ) : dot (γ' t) (r₁ t) = 0 := by
  unfold dot
  rw [Fin.sum_univ_three]
  dsimp only [γ', r₁, Fin.isValue]
  ring

private lemma dot_r₁_r₁ (t : ℝ) : dot (r₁ t) (r₁ t) = (1 / 2 : ℝ) ^ 2 := by
  unfold dot
  rw [Fin.sum_univ_three]
  dsimp only [r₁, Fin.isValue]
  have h := Real.cos_sq_add_sin_sq t
  nlinarith

private lemma dot_γ'_r₁' (t : ℝ) : dot (γ' t) (r₁' t) = (3 / 10 : ℝ) := by
  unfold dot
  rw [Fin.sum_univ_three]
  dsimp only [γ', r₁', Fin.isValue]
  have h := Real.sin_sq_add_cos_sq t
  nlinarith

private lemma dot_add_right (u v w : Point) : dot u (v + w) = dot u v + dot u w := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_add]

private lemma dot_smul_right (u v : Point) (a : ℝ) : dot u (a • v) = a * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [smul_eq_mul]
  ring

private lemma trig_const_on_open {J : Set ℝ} (hJopen : IsOpen J) (hJne : J.Nonempty)
    {A B C : ℝ} (hconst : ∀ t ∈ J, A * Real.cos t + B * Real.sin t = C) :
    A = 0 ∧ B = 0 := by
  obtain ⟨t₀, ht₀⟩ := hJne
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hJopen t₀ ht₀
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδpos : 0 < δ := lt_min (half_pos hεpos) (by norm_num)
  have hδltε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεpos)
  have hδle : δ ≤ 1 / 4 := min_le_right _ _
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hδltpi : δ < Real.pi := by linarith
  have hp : t₀ + δ ∈ J := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hδpos, hδltε])
  have hm : t₀ - δ ∈ J := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hδpos, hδltε])
  have h0 := hconst t₀ ht₀
  have h1 := hconst (t₀ + δ) hp
  have h2 := hconst (t₀ - δ) hm
  rw [Real.cos_add, Real.sin_add] at h1
  rw [Real.cos_sub, Real.sin_sub] at h2
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδpos hδltpi
  have hcos_lt : Real.cos δ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨hδpos.le, hδltpi.le⟩ hδpos
  have heq1 : (-A * Real.sin t₀ + B * Real.cos t₀) * Real.sin δ = 0 := by linarith
  have heq2 : (A * Real.cos t₀ + B * Real.sin t₀) * (Real.cos δ - 1) = 0 := by linarith
  have hu : -A * Real.sin t₀ + B * Real.cos t₀ = 0 :=
    (mul_eq_zero.mp heq1).resolve_right hsin_pos.ne'
  have hv : A * Real.cos t₀ + B * Real.sin t₀ = 0 :=
    (mul_eq_zero.mp heq2).resolve_right (sub_ne_zero.mpr hcos_lt.ne)
  have hsc := Real.sin_sq_add_cos_sq t₀
  constructor
  · have : A * (Real.sin t₀ ^ 2 + Real.cos t₀ ^ 2) =
        (A * Real.cos t₀ + B * Real.sin t₀) * Real.cos t₀ -
        (-A * Real.sin t₀ + B * Real.cos t₀) * Real.sin t₀ := by ring
    rw [hsc, hu, hv] at this
    linarith
  · have : B * (Real.sin t₀ ^ 2 + Real.cos t₀ ^ 2) =
        (A * Real.cos t₀ + B * Real.sin t₀) * Real.sin t₀ +
        (-A * Real.sin t₀ + B * Real.cos t₀) * Real.cos t₀ := by ring
    rw [hsc, hu, hv] at this
    linarith

private lemma two_pts_of_open {K : Set ℝ} (hKopen : IsOpen K) (hKne : K.Nonempty) :
    ∃ s₁ ∈ K, ∃ s₂ ∈ K, s₁ ≠ s₂ := by
  obtain ⟨s₁, hs₁⟩ := hKne
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hKopen s₁ hs₁
  refine ⟨s₁, hs₁, s₁ + ε / 2, hball ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have : s₁ + ε / 2 - s₁ = ε / 2 := by ring
  rw [this, abs_of_pos (half_pos hεpos)]
  linarith

private lemma isRibbon_r₀ : IsRibbon 1 (1 / 2) γ r₀ where
  smooth := contDiff_r₀
  embedded := by
    intro x hx y hy hxy
    have h2 : parametrization γ r₀ x 2 = parametrization γ r₀ y 2 := congrFun hxy 2
    simp only [parametrization, Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ, r₀, Fin.isValue,
      zero_add] at h2
    have hs : x.2 = y.2 := by linarith
    have h0 : parametrization γ r₀ x 0 = parametrization γ r₀ y 0 := congrFun hxy 0
    simp only [parametrization, Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ, r₀, Fin.isValue,
      mul_zero, add_zero] at h0
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hx1 : x.1 ∈ Icc 0 Real.pi := ⟨hx.1.1, by linarith [hx.1.2]⟩
    have hy1 : y.1 ∈ Icc 0 Real.pi := ⟨hy.1.1, by linarith [hy.1.2]⟩
    have ht : x.1 = y.1 := Real.strictAntiOn_cos.injOn hx1 hy1 h0
    exact Prod.ext ht hs
  compact := by
    have hcont : Continuous (parametrization γ r₀) :=
      (contDiff_γ.continuous.comp continuous_fst).add
        (continuous_snd.smul (contDiff_r₀.continuous.comp continuous_fst))
    exact (isCompact_Icc.prod isCompact_Icc).image hcont
  regular := by
    intro t _ s _ ⟨a, ha⟩
    rw [deriv_γ, deriv_r₀, smul_zero, add_zero] at ha
    have hdot := congrArg (dot (γ' t)) ha
    rw [dot_γ'_γ', dot_smul_right, dot_γ'_r₀, mul_zero] at hdot
    norm_num at hdot
  transverse := by
    intro t _
    unfold spanSq
    rw [deriv_γ, dot_r₀_r₀, dot_γ'_r₀, dot_γ'_γ']
    norm_num
  constantWidth := by
    intro t _
    unfold spanSq
    rw [deriv_γ, dot_r₀_r₀, dot_γ'_r₀, dot_γ'_γ']
    norm_num
  flat := by
    intro t _
    rw [deriv_γ, deriv_r₀]
    unfold triple
    simp
  nonplanar := by
    intro J K hJopen hJne _ hKopen hKne _ n c hplane
    obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := two_pts_of_open hKopen hKne
    have hconst : ∀ t ∈ J, n 0 * Real.cos t + n 1 * Real.sin t = c - n 2 * (s₁ * (1 / 2)) := by
      intro t ht
      have h := hplane t ht s₁ hs₁
      unfold dot parametrization at h
      rw [Fin.sum_univ_three] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ, r₀, Fin.isValue,
        mul_zero, add_zero, zero_add] at h
      linarith
    obtain ⟨hn0, hn1⟩ := trig_const_on_open hJopen hJne hconst
    obtain ⟨t₀, ht₀⟩ := hJne
    have hp1 := hplane t₀ ht₀ s₁ hs₁
    have hp2 := hplane t₀ ht₀ s₂ hs₂
    unfold dot parametrization at hp1 hp2
    rw [Fin.sum_univ_three] at hp1 hp2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ, r₀, Fin.isValue,
      mul_zero, add_zero, zero_add, hn0, hn1, zero_mul] at hp1 hp2
    have hn2 : n 2 = 0 := by
      have hmul : n 2 * (s₁ - s₂) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)
    funext i
    fin_cases i
    · exact hn0
    · exact hn1
    · exact hn2

private lemma isRibbon_r₁ : IsRibbon 1 (1 / 2) γ r₁ where
  smooth := contDiff_r₁
  embedded := by
    intro x hx y hy hxy
    have h2 : parametrization γ r₁ x 2 = parametrization γ r₁ y 2 := congrFun hxy 2
    simp only [parametrization, Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ, r₁, Fin.isValue,
      zero_add] at h2
    have hs : x.2 = y.2 := by linarith
    have h0 : parametrization γ r₁ x 0 = parametrization γ r₁ y 0 := congrFun hxy 0
    simp only [parametrization, Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ, r₁, Fin.isValue] at h0
    rw [hs] at h0
    have hfac : 0 < 1 + y.2 * (3 / 10 : ℝ) := by linarith [hy.2.1]
    have hcos : Real.cos x.1 = Real.cos y.1 := by
      have : (1 + y.2 * (3 / 10 : ℝ)) * (Real.cos x.1 - Real.cos y.1) = 0 := by linarith
      have hsub := (mul_eq_zero.mp this).resolve_left hfac.ne'
      linarith
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hx1 : x.1 ∈ Icc 0 Real.pi := ⟨hx.1.1, by linarith [hx.1.2]⟩
    have hy1 : y.1 ∈ Icc 0 Real.pi := ⟨hy.1.1, by linarith [hy.1.2]⟩
    have ht : x.1 = y.1 := Real.strictAntiOn_cos.injOn hx1 hy1 hcos
    exact Prod.ext ht hs
  compact := by
    have hcont : Continuous (parametrization γ r₁) :=
      (contDiff_γ.continuous.comp continuous_fst).add
        (continuous_snd.smul (contDiff_r₁.continuous.comp continuous_fst))
    exact (isCompact_Icc.prod isCompact_Icc).image hcont
  regular := by
    intro t _ s hs ⟨a, ha⟩
    rw [deriv_γ, deriv_r₁] at ha
    have hdot := congrArg (dot (γ' t)) ha
    rw [dot_add_right, dot_smul_right, dot_smul_right,
      dot_γ'_γ', dot_γ'_r₁', dot_γ'_r₁, mul_zero] at hdot
    linarith [hs.1]
  transverse := by
    intro t _
    unfold spanSq
    rw [deriv_γ, dot_r₁_r₁, dot_γ'_r₁, dot_γ'_γ']
    norm_num
  constantWidth := by
    intro t _
    unfold spanSq
    rw [deriv_γ, dot_r₁_r₁, dot_γ'_r₁, dot_γ'_γ']
    norm_num
  flat := by
    intro t _
    rw [deriv_γ, deriv_r₁]
    unfold triple
    dsimp only [γ', r₁, r₁', Fin.isValue]
    ring
  nonplanar := by
    intro J K hJopen hJne _ hKopen hKne hKsub n c hplane
    obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := two_pts_of_open hKopen hKne
    have hs₁_gt : -1 < s₁ := (hKsub hs₁).1
    have hfac : 0 < 1 + s₁ * (3 / 10 : ℝ) := by linarith
    have hconst : ∀ t ∈ J,
        (n 0 * (1 + s₁ * (3 / 10 : ℝ))) * Real.cos t +
        (n 1 * (1 + s₁ * (3 / 10 : ℝ))) * Real.sin t = c - n 2 * (s₁ * (4 / 10 : ℝ)) := by
      intro t ht
      have h := hplane t ht s₁ hs₁
      unfold dot parametrization at h
      rw [Fin.sum_univ_three] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ, r₁, Fin.isValue, zero_add] at h
      linarith
    obtain ⟨hA, hB⟩ := trig_const_on_open hJopen hJne hconst
    have hn0 : n 0 = 0 := (mul_eq_zero.mp hA).resolve_right hfac.ne'
    have hn1 : n 1 = 0 := (mul_eq_zero.mp hB).resolve_right hfac.ne'
    obtain ⟨t₀, ht₀⟩ := hJne
    have hp1 := hplane t₀ ht₀ s₁ hs₁
    have hp2 := hplane t₀ ht₀ s₂ hs₂
    unfold dot parametrization at hp1 hp2
    rw [Fin.sum_univ_three] at hp1 hp2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ, r₁, Fin.isValue,
      zero_add, hn0, hn1, zero_mul] at hp1 hp2
    have hn2 : n 2 = 0 := by
      have hmul : n 2 * (s₁ - s₂) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)
    funext i
    fin_cases i
    · exact hn0
    · exact hn1
    · exact hn2

private lemma rulingAngle_r₀ (t : ℝ) : rulingAngle (deriv γ t) (r₀ t) = Real.pi / 2 := by
  unfold rulingAngle
  rw [deriv_γ, dot_γ'_r₀, zero_div, Real.arccos_zero]

private lemma rulingAngle_r₁ (t : ℝ) : rulingAngle (deriv γ t) (r₁ t) = Real.pi / 2 := by
  unfold rulingAngle
  rw [deriv_γ, dot_γ'_r₁, zero_div, Real.arccos_zero]

private theorem disproof_main : ¬ (type_of% @OMA.S_arxiv_2104_12382.main) := by
  intro hmain
  have heq : surface 1 γ r₀ = surface 1 γ r₁ :=
    hmain 1 (1 / 2) (by norm_num) (by norm_num) γ (fun _ => Real.pi / 2)
      contDiff_γ (fun t _ => deriv_γ_ne_zero t)
      (fun _ _ => ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
      r₀ r₁ isRibbon_r₀ isRibbon_r₁
      (fun t _ => rulingAngle_r₀ t) (fun t _ => rulingAngle_r₁ t)
  have hmem1 : parametrization γ r₁ (0, 1) ∈ surface 1 γ r₁ :=
    ⟨(0, 1), ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩⟩, rfl⟩
  rw [← heq] at hmem1
  obtain ⟨⟨t, s⟩, _, hpt⟩ := hmem1
  have h0 : parametrization γ r₀ (t, s) 0 = parametrization γ r₁ (0, 1) 0 := congrFun hpt 0
  have h1 : parametrization γ r₀ (t, s) 1 = parametrization γ r₁ (0, 1) 1 := congrFun hpt 1
  simp only [parametrization, Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ, r₀, r₁, Fin.isValue,
    mul_zero, add_zero, Real.cos_zero, Real.sin_zero] at h0 h1
  have hsc := Real.cos_sq_add_sin_sq t
  rw [h0, h1] at hsc
  norm_num at hsc

end OMA.D_arxiv_2104_12382

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2104_12382.main) :=
  OMA.D_arxiv_2104_12382.disproof_main
