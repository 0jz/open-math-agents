import OMAStatements.S_mo_359553
import Mathlib
open OMA.S_mo_359553

theorem OMA.solution : type_of% @OMA.S_mo_359553.main := by
  intro w hw
  let v (i : Fin 2) (t : ℝ) := derivWithin (w i) I (Set.projIcc 0 1 (by norm_num) t)
  have hv (i) : Continuous (v i) := ((hw i).continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)).restrict.comp continuous_projIcc
  let s (t : ℝ) := Real.sqrt (v 0 t ^ 2 + v 1 t ^ 2)
  have hs : Continuous s := (((hv 0).pow 2).add ((hv 1).pow 2)).sqrt
  let θ (t : ℝ) := ∫ x in (0 : ℝ)..t, s x
  have hd (t) : HasDerivAt θ (s t) t := intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable ..) (hs.stronglyMeasurableAtFilter ..) hs.continuousAt
  have hc : ContDiff ℝ 1 θ := contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, by simpa only [show deriv θ = s from funext fun t => (hd t).deriv] using hs⟩
  let γ : Fin 3 → ℝ → ℝ := ![fun t => Real.cos (θ t), fun t => Real.sin (θ t), fun _ => 0]
  refine ⟨γ, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact Real.contDiff_cos.comp hc
    · exact Real.contDiff_sin.comp hc
    · exact contDiff_const
  · intro t ht
    have h0 : deriv (γ 0) t = -Real.sin (θ t) * s t := ((Real.hasDerivAt_cos _).comp t (hd t)).deriv
    have h1 : deriv (γ 1) t = Real.cos (θ t) * s t := ((Real.hasDerivAt_sin _).comp t (hd t)).deriv
    have h2 : deriv (γ 2) t = 0 := (hasDerivAt_const t (0 : ℝ)).deriv
    constructor
    · change (∑ i, γ i t ^ 2) = 1
      simp [Fin.sum_univ_three, γ, Real.cos_sq_add_sin_sq]
    · rw [Fin.sum_univ_three, Fin.sum_univ_two, h0, h1, h2]
      have hs2 : s t ^ 2 = derivWithin (w 0) I t ^ 2 + derivWithin (w 1) I t ^ 2 := by
        simp only [s, v, Set.projIcc_of_mem _ ht]
        apply Real.sq_sqrt
        positivity
      rw [← hs2]
      linear_combination (s t)^2 * Real.sin_sq_add_cos_sq (θ t)
