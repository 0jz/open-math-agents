import OMAStatements.S_mo_269868
import Mathlib

open OMA.S_mo_269868 SchwartzMap MeasureTheory Real
open scoped FourierTransform

private noncomputable def e1 : Plane := EuclideanSpace.single 0 (1 : ℝ)

private lemma e1_ne_zero : e1 ≠ 0 := by
  intro h
  have := congrArg (fun v : Plane => v 0) h
  simp [e1] at this

private lemma e1_inner (x : Plane) : inner ℝ x e1 = x 0 := by
  simp [e1, EuclideanSpace.inner_single_right]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269868.main) := by
  intro hmain
  let A : Set SPlane := {f : SPlane | f 0 = f e1}
  have hA : IsM1Subalgebra A := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro f hf g hg
      change f 0 + g 0 = f e1 + g e1
      rw [hf, hg]
    · intro c f hf
      change c * f 0 = c * f e1
      rw [hf]
    · intro f hf g hg
      change f 0 * g 0 = f e1 * g e1
      rw [hf, hg]
  have hnotSep : ¬ SeparatesCompacts A := by
    intro hsep
    let K : Fin 2 → Set Plane := ![({0} : Set Plane), ({e1} : Set Plane)]
    have hKc : ∀ i, IsCompact (K i) := fun i => by fin_cases i <;> exact isCompact_singleton
    have hKd : Pairwise (fun i j => Disjoint (K i) (K j)) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact Set.disjoint_singleton.mpr e1_ne_zero.symm
      · exact Set.disjoint_singleton.mpr e1_ne_zero
      · exact absurd rfl hij
    rcases hsep 2 K hKc hKd with ⟨f, hfA, hfdisj⟩
    have h01 := hfdisj (by decide : (0 : Fin 2) ≠ 1)
    have hmem0 : f 0 ∈ f '' K 0 := ⟨0, rfl, rfl⟩
    have hmem1 : f 0 ∈ f '' K 1 := ⟨e1, rfl, hfA.symm⟩
    exact Set.disjoint_left.mp h01 hmem0 hmem1
  have hSepF : SeparatesCompacts ((𝓕 : SPlane → SPlane) '' A) := by
    intro n K hKc hKd
    have hUcomp : IsCompact (⋃ i : Fin n, K i) := isCompact_iUnion hKc
    rcases hUcomp.isBounded.subset_closedBall (0 : Plane) with ⟨R₀, hR₀⟩
    let R : ℝ := max R₀ 1
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hUsub : ⋃ i : Fin n, K i ⊆ Metric.closedBall (0 : Plane) R :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    let b₁ : ContDiffBump (0 : Plane) := ⟨R, R + 1, hRpos, by linarith⟩
    let coordFun : Plane → ℂ := fun x => (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
    have hcoordSmooth : ContDiff ℝ (⊤ : ℕ∞) coordFun := by
      have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane => x 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane => x 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      exact (Complex.ofRealCLM.contDiff.comp h0).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h1))
    let g0Fun : Plane → ℂ := fun x => (b₁ x : ℂ) * coordFun x
    have hg0Smooth : ContDiff ℝ (⊤ : ℕ∞) g0Fun :=
      (Complex.ofRealCLM.contDiff.comp b₁.contDiff).mul hcoordSmooth
    have hg0Supp : HasCompactSupport g0Fun :=
      (b₁.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
    let g₀ : SPlane := hg0Supp.toSchwartzMap hg0Smooth
    obtain ⟨m, hm⟩ := exists_nat_gt (R + 2)
    let x₀ : Plane := ((m : ℝ) + 1 / 2) • e1
    let b₂ : ContDiffBump x₀ := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
    let ψFun : Plane → ℂ := fun x => (b₂ x : ℂ)
    have hψSmooth : ContDiff ℝ (⊤ : ℕ∞) ψFun :=
      Complex.ofRealCLM.contDiff.comp b₂.contDiff
    have hψSupp : HasCompactSupport ψFun :=
      b₂.hasCompactSupport.comp_left Complex.ofReal_zero
    let ψ : SPlane := hψSupp.toSchwartzMap hψSmooth
    have hψ_zero_ball : ∀ x ∈ Metric.closedBall (0 : Plane) R, ψ x = 0 := by
      intro x hx
      have hnx : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hnx₀ : ‖x₀‖ = (m : ℝ) + 1 / 2 := by
        have he1n : ‖e1‖ = 1 := by simp [e1]
        rw [norm_smul, he1n, mul_one, Real.norm_of_nonneg (by positivity)]
      have hdist : b₂.rOut ≤ dist x x₀ := by
        rw [dist_eq_norm]
        have htri := norm_sub_norm_le x₀ x
        rw [norm_sub_rev] at htri
        dsimp [b₂]
        linarith
      change (b₂ x : ℂ) = 0
      rw [b₂.zero_of_le_dist hdist, Complex.ofReal_zero]
    have hψ_ne : (𝓕⁻ ψ) 0 ≠ (𝓕⁻ ψ) e1 := by
      intro heq
      have hdiff0 : ((𝓕⁻ ψ) 0 - (𝓕⁻ ψ) e1).re = 0 := by rw [heq, sub_self, Complex.zero_re]
      have h0 : (𝓕⁻ ψ) 0 = ∫ x : Plane, (b₂ x : ℂ) := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
        simp [ψ, ψFun]
      have h1 : (𝓕⁻ ψ) e1 = ∫ x : Plane, Complex.exp (2 * π * Complex.I * (x 0 : ℂ)) * (b₂ x : ℂ) := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
        congr 1; ext x
        simp [ψ, ψFun, e1_inner]
        left; congr 1; ring
      have hint0 : Integrable (fun x : Plane => (b₂ x : ℂ)) volume := ψ.integrable
      have hint1 : Integrable
          (fun x : Plane => Complex.exp (2 * π * Complex.I * (x 0 : ℂ)) * (b₂ x : ℂ)) volume := by
        have hcont : Continuous (fun x : Plane =>
            Complex.exp (2 * π * Complex.I * (x 0 : ℂ)) * (b₂ x : ℂ)) :=
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous))).mul
            (Complex.continuous_ofReal.comp b₂.continuous)
        have hsupp : HasCompactSupport (fun x : Plane =>
            Complex.exp (2 * π * Complex.I * (x 0 : ℂ)) * (b₂ x : ℂ)) :=
          (b₂.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left
        exact hcont.integrable_of_hasCompactSupport hsupp
      have hsub : (𝓕⁻ ψ) 0 - (𝓕⁻ ψ) e1 =
          ∫ x : Plane, (1 - Complex.exp (2 * π * Complex.I * (x 0 : ℂ))) * (b₂ x : ℂ) := by
        rw [h0, h1, ← integral_sub hint0 hint1]
        congr 1; ext x; ring
      have hint_sub : Integrable
          (fun x : Plane => (1 - Complex.exp (2 * π * Complex.I * (x 0 : ℂ))) * (b₂ x : ℂ)) volume := by
        convert hint0.sub hint1 using 1
        ext x; dsimp only [Pi.sub_apply]; ring
      have hre : ((𝓕⁻ ψ) 0 - (𝓕⁻ ψ) e1).re =
          ∫ x : Plane, (1 - Real.cos (2 * π * x 0)) * b₂ x := by
        rw [hsub]
        have hclm := Complex.reCLM.integral_comp_comm hint_sub
        change Complex.reCLM (∫ x : Plane,
          (1 - Complex.exp (2 * π * Complex.I * (x 0 : ℂ))) * (b₂ x : ℂ)) = _
        rw [← hclm]
        congr 1; ext x
        change ((1 - Complex.exp (2 * π * Complex.I * (x 0 : ℂ))) * (b₂ x : ℂ)).re = _
        have hexp_re : (Complex.exp (2 * π * Complex.I * (x 0 : ℂ))).re = Real.cos (2 * π * x 0) := by
          have : (2 * π * Complex.I * (x 0 : ℂ)) = ((2 * π * x 0 : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
            neg_zero, add_zero]
        simp [Complex.mul_re, hexp_re]
      have hle_pt : ∀ x : Plane, b₂ x ≤ (1 - Real.cos (2 * π * x 0)) * b₂ x := by
        intro x
        by_cases hx : x ∈ Metric.ball x₀ b₂.rOut
        · have hx0 : |x 0 - ((m : ℝ) + 1 / 2)| < 1 / 8 := by
            have h1 : dist (x 0) (x₀ 0) ≤ dist x x₀ := by
              rw [Real.dist_eq, dist_eq_norm]
              exact PiLp.norm_apply_le (x - x₀) (0 : Fin 2)
            have hx00 : x₀ 0 = (m : ℝ) + 1 / 2 := by simp [x₀, e1]
            rw [hx00, Real.dist_eq] at h1
            have h2 : dist x x₀ < 1 / 8 := hx
            linarith
          have hcos : Real.cos (2 * π * x 0) ≤ 0 := by
            have hper : Real.cos (2 * π * x 0) = Real.cos (2 * π * (x 0 - (m : ℝ))) := by
              have : 2 * π * x 0 = 2 * π * (x 0 - (m : ℝ)) + (m : ℤ) * (2 * π) := by
                push_cast; ring
              rw [this, Real.cos_add_int_mul_two_pi]
            rw [hper]
            have hlo : π / 2 ≤ 2 * π * (x 0 - (m : ℝ)) := by
              have := (abs_lt.mp hx0).1
              nlinarith [Real.pi_pos]
            have hhi : 2 * π * (x 0 - (m : ℝ)) ≤ π + π / 2 := by
              have := (abs_lt.mp hx0).2
              nlinarith [Real.pi_pos]
            exact Real.cos_nonpos_of_pi_div_two_le_of_le hlo hhi
          have hnonneg : 0 ≤ b₂ x := b₂.nonneg
          nlinarith
        · have hzero : b₂ x = 0 := b₂.zero_of_le_dist (not_lt.mp hx)
          rw [hzero, mul_zero]
      have hint_b2 : Integrable (fun x : Plane => b₂ x) volume :=
        b₂.continuous.integrable_of_hasCompactSupport b₂.hasCompactSupport
      have hint_rhs : Integrable (fun x : Plane => (1 - Real.cos (2 * π * x 0)) * b₂ x) volume := by
        have hcont : Continuous (fun x : Plane => (1 - Real.cos (2 * π * x 0)) * b₂ x) :=
          (continuous_const.sub (Real.continuous_cos.comp
            (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous))).mul b₂.continuous
        exact hcont.integrable_of_hasCompactSupport b₂.hasCompactSupport.mul_left
      have hpos : 0 < ∫ x : Plane, b₂ x := b₂.integral_pos
      have hineq : ∫ x : Plane, b₂ x ≤ ∫ x : Plane, (1 - Real.cos (2 * π * x 0)) * b₂ x :=
        integral_mono hint_b2 hint_rhs hle_pt
      linarith
    let c : ℂ := ((𝓕⁻ g₀) 0 - (𝓕⁻ g₀) e1) / ((𝓕⁻ ψ) 0 - (𝓕⁻ ψ) e1)
    let g : SPlane := g₀ - c • ψ
    have hg_mem : g ∈ (𝓕 : SPlane → SPlane) '' A := by
      refine ⟨𝓕⁻ g, ?_, FourierTransform.fourier_fourierInv_eq g⟩
      change (𝓕⁻ g) 0 = (𝓕⁻ g) e1
      have hlin : 𝓕⁻ g = 𝓕⁻ g₀ - c • 𝓕⁻ ψ := by
        change FourierTransform.fourierInvCLM ℂ SPlane (g₀ - c • ψ) =
          FourierTransform.fourierInvCLM ℂ SPlane g₀ - c • FourierTransform.fourierInvCLM ℂ SPlane ψ
        rw [map_sub, map_smul]
      rw [hlin]
      have hdenom : (𝓕⁻ ψ) 0 - (𝓕⁻ ψ) e1 ≠ 0 := sub_ne_zero.mpr hψ_ne
      change (𝓕⁻ g₀) 0 - c * (𝓕⁻ ψ) 0 = (𝓕⁻ g₀) e1 - c * (𝓕⁻ ψ) e1
      dsimp only [c]
      field_simp [hdenom]
      ring
    refine ⟨g, hg_mem, ?_⟩
    intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hxB : x ∈ Metric.closedBall (0 : Plane) R := hUsub (Set.mem_iUnion.mpr ⟨i, hx⟩)
    have hyB : y ∈ Metric.closedBall (0 : Plane) R := hUsub (Set.mem_iUnion.mpr ⟨j, hy⟩)
    have hgx : g x = coordFun x := by
      change g₀ x - c * ψ x = coordFun x
      rw [hψ_zero_ball x hxB, mul_zero, sub_zero]
      change (b₁ x : ℂ) * coordFun x = coordFun x
      rw [b₁.one_of_mem_closedBall hxB, Complex.ofReal_one, one_mul]
    have hgy : g y = coordFun y := by
      change g₀ y - c * ψ y = coordFun y
      rw [hψ_zero_ball y hyB, mul_zero, sub_zero]
      change (b₁ y : ℂ) * coordFun y = coordFun y
      rw [b₁.one_of_mem_closedBall hyB, Complex.ofReal_one, one_mul]
    rw [hgx, hgy] at hxy
    have hxy_eq : x = y := by
      ext k
      fin_cases k
      · have := congrArg Complex.re hxy
        simpa [coordFun] using this.symm
      · have := congrArg Complex.im hxy
        simpa [coordFun] using this.symm
    subst hxy_eq
    exact Set.disjoint_left.mp (hKd hij) hx hy
  exact hnotSep ((hmain.1 A hA).mpr hSepF)
