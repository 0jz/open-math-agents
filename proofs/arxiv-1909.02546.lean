import OMAStatements.S_arxiv_1909_02546
import Mathlib

namespace OMAaux

open MeasureTheory ProbabilityTheory Real OMA.S_arxiv_1909_02546

lemma hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : Real.tanh = (fun y => Real.sinh y / Real.cosh y) := by
    funext y
    rw [Real.tanh_eq_sinh_div_cosh]
  rw [e]
  refine HasDerivAt.congr_deriv h ?_
  field_simp

lemma hasDerivAt_inner (θ T t : ℝ) : HasDerivAt (fun s => θ * (T - s)) (-θ) t := by
  have h := ((hasDerivAt_id t).const_sub T).const_mul θ
  simpa using h

lemma hasDerivAt_tanh_inner (θ T t : ℝ) :
    HasDerivAt (fun s => Real.tanh (θ * (T - s)))
      ((1 - Real.tanh (θ * (T - t)) ^ 2) * (-θ)) t := by
  have h := (hasDerivAt_tanh' (θ * (T - t))).comp t (hasDerivAt_inner θ T t)
  exact h

lemma hasDerivAt_logcosh_inner (θ T t : ℝ) :
    HasDerivAt (fun s => Real.log (Real.cosh (θ * (T - s))))
      (Real.tanh (θ * (T - t)) * (-θ)) t := by
  have hc : Real.cosh (θ * (T - t)) ≠ 0 := (Real.cosh_pos _).ne'
  have h1 : HasDerivAt (fun s => Real.cosh (θ * (T - s)))
      (Real.sinh (θ * (T - t)) * (-θ)) t := by
    have h := (Real.hasDerivAt_cosh (θ * (T - t))).comp t (hasDerivAt_inner θ T t)
    exact h
  have h2 := h1.log hc
  refine HasDerivAt.congr_deriv h2 ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  ring

lemma dV (θ T t : ℝ) : HasDerivAt (Vf θ T) (Vf θ T t ^ 2 - θ ^ 2) t := by
  have h : HasDerivAt (Vf θ T) (θ * ((1 - Real.tanh (θ * (T - t)) ^ 2) * -θ)) t :=
    (hasDerivAt_tanh_inner θ T t).const_mul θ
  refine h.congr_deriv ?_
  simp only [Vf]
  ring

lemma db (θ z T : ℝ) (hθ : 0 < θ) (t : ℝ) :
    HasDerivAt (bf θ z T) (Vf θ T t * bf θ z T t - z) t := by
  have hθ' : θ ≠ 0 := hθ.ne'
  have h : HasDerivAt (bf θ z T) (z / θ * ((1 - Real.tanh (θ * (T - t)) ^ 2) * -θ)) t :=
    (hasDerivAt_tanh_inner θ T t).const_mul (z / θ)
  refine h.congr_deriv ?_
  simp only [Vf, bf]
  field_simp
  ring

lemma dγ (θ z T : ℝ) (hθ : 0 < θ) (t : ℝ) :
    HasDerivAt (fun s => 2 * γf θ z T s) (bf θ z T t ^ 2 - Vf θ T t) t := by
  have hθ' : θ ≠ 0 := hθ.ne'
  have hu : HasDerivAt (fun s => -(θ * (T - s))) (-(-θ)) t := (hasDerivAt_inner θ T t).neg
  have ht := hasDerivAt_tanh_inner θ T t
  have hl := hasDerivAt_logcosh_inner θ T t
  have h1 : HasDerivAt
      (fun s => z ^ 2 / θ ^ 3 * (-(θ * (T - s)) + Real.tanh (θ * (T - s))))
      (z ^ 2 / θ ^ 3 * (-(-θ) + (1 - Real.tanh (θ * (T - t)) ^ 2) * -θ)) t :=
    (hu.add ht).const_mul (z ^ 2 / θ ^ 3)
  have h2 : HasDerivAt
      (fun s => Real.log (Real.cosh (θ * (T - s))) +
        z ^ 2 / θ ^ 3 * (-(θ * (T - s)) + Real.tanh (θ * (T - s))))
      (Real.tanh (θ * (T - t)) * -θ +
        z ^ 2 / θ ^ 3 * (-(-θ) + (1 - Real.tanh (θ * (T - t)) ^ 2) * -θ)) t :=
    hl.add h1
  have h3 : HasDerivAt (fun s => 2 * γf θ z T s)
      (2 * ((Real.tanh (θ * (T - t)) * -θ +
        z ^ 2 / θ ^ 3 * (-(-θ) + (1 - Real.tanh (θ * (T - t)) ^ 2) * -θ)) / 2)) t :=
    (h2.div_const 2).const_mul 2
  refine h3.congr_deriv ?_
  simp only [Vf, bf]
  field_simp
  ring

lemma part2 (θ T : ℝ) (hθ : 0 < θ) (hT : 0 < T) :
    ∫ z, Real.exp (-(γf θ z T 0)) ∂(gaussianReal 0 (θ ^ 2 / T).toNNReal) =
      Real.sqrt (θ * T / Real.sinh (θ * T)) := by
  have hθ' : θ ≠ 0 := hθ.ne'
  have hT' : T ≠ 0 := hT.ne'
  have hvpos : 0 < θ ^ 2 / T := by positivity
  have hv : (θ ^ 2 / T).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hvpos).ne'
  have hcoe : (((θ ^ 2 / T).toNNReal : NNReal) : ℝ) = θ ^ 2 / T :=
    Real.coe_toNNReal _ hvpos.le
  have hc : 0 < Real.cosh (θ * T) := Real.cosh_pos _
  have hc' : Real.cosh (θ * T) ≠ 0 := hc.ne'
  have hs : 0 < Real.sinh (θ * T) := Real.sinh_pos_iff.mpr (mul_pos hθ hT)
  have hs' : Real.sinh (θ * T) ≠ 0 := hs.ne'
  have hπ : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
  have e : ∀ A X Y : ℝ, A * Real.exp X * Real.exp Y = A * Real.exp (X + Y) := by
    intro A X Y
    rw [mul_assoc, ← Real.exp_add]
  have key : ∀ x : ℝ,
      gaussianPDFReal 0 (θ ^ 2 / T).toNNReal x • Real.exp (-(γf θ x T 0)) =
        ((√(2 * π * (θ ^ 2 / T)))⁻¹ * (√(Real.cosh (θ * T)))⁻¹) *
          Real.exp (-(Real.tanh (θ * T) / (2 * θ ^ 3)) * x ^ 2) := by
    intro x
    have h1 : (√(Real.cosh (θ * T)))⁻¹ = Real.exp (-(Real.log (Real.cosh (θ * T)) / 2)) := by
      rw [Real.exp_neg, Real.exp_half, Real.exp_log hc]
    have h2 : gaussianPDFReal 0 (θ ^ 2 / T).toNNReal x =
        (√(2 * π * (θ ^ 2 / T)))⁻¹ * Real.exp (-(x ^ 2) / (2 * (θ ^ 2 / T))) := by
      rw [gaussianPDFReal, hcoe, sub_zero]
    rw [h2, h1, smul_eq_mul, e, e]
    congr 2
    simp only [γf, sub_zero]
    field_simp
    ring
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp_rw [key]
  rw [integral_const_mul, integral_gaussian]
  have hA : (0 : ℝ) ≤ (2 * π * (θ ^ 2 / T))⁻¹ := by positivity
  have hB : (0 : ℝ) ≤ (Real.cosh (θ * T))⁻¹ := inv_nonneg.mpr hc.le
  rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul hA, ← Real.sqrt_mul (mul_nonneg hA hB)]
  congr 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

end OMAaux

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_02546.main := by
  refine ⟨?_, ?_⟩
  · intro θ z T hθ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      exact OMAaux.dV θ T t
    · intro t
      exact OMAaux.db θ z T hθ t
    · intro t
      exact OMAaux.dγ θ z T hθ t
    · simp [OMA.S_arxiv_1909_02546.Vf]
    · simp [OMA.S_arxiv_1909_02546.bf]
    · simp [OMA.S_arxiv_1909_02546.γf]
  · intro θ T hθ hT
    exact OMAaux.part2 θ T hθ hT
