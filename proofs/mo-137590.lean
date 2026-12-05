import OMAStatements.S_mo_137590
import Mathlib

open MeasureTheory
open scoped Interval Matrix Matrix.Norms.Elementwise

namespace OMA.S_mo_137590

theorem coeff_cont (p q : ℕ) (u : V → M (p+q)) (hu : ContDiff ℝ ⊤ u)
    (hdet : ∀ s, (u s).det = 1) : Continuous (coeff u) := by
  have hinv : ∀ s, (u s)⁻¹ = (u s).adjugate := by
    intro s
    rw [Matrix.inv_def, hdet s]
    simp
  have hc1 : Continuous fun s => (u s)⁻¹ := by
    have h1 : (fun s => (u s)⁻¹) = fun s => (u s).adjugate := funext hinv
    rw [h1]
    exact hu.continuous.matrix_adjugate
  have hc2 : ∀ v : V, Continuous fun s => fderiv ℝ u s v := by
    intro v
    exact (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hA : ∀ v : V, Continuous fun s => (u s)⁻¹ * (fderiv ℝ u s v) :=
    fun v => hc1.mul (hc2 v)
  have ha := hA (1,0,0)
  have hb := hA (0,1,0)
  have hc := hA (0,0,1)
  unfold coeff
  apply Continuous.matrix_trace
  exact ((((((ha.mul hb).mul hc).add ((hb.mul hc).mul ha)).add ((hc.mul ha).mul hb)).sub
    ((ha.mul hc).mul hb)).sub ((hb.mul ha).mul hc)).sub ((hc.mul hb).mul ha)

end OMA.S_mo_137590

open OMA.S_mo_137590 in
theorem OMA.solution : type_of% @OMA.S_mo_137590.main := by
  intro p q u hu h
  have hc : Continuous (coeff u) := coeff_cont p q u hu (fun s => (h s).2)
  refine ⟨?_, ?_, ?_⟩
  · have hunc : Continuous (Function.uncurry (fun (s : V) (r : ℝ) => coeff u (r, s.2))) := by
      have h1 : Continuous fun p : V × ℝ => ((p.2, p.1.2) : V) := by fun_prop
      exact hc.comp h1
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (s : V) (r : ℝ) => coeff u (r, s.2)) hunc continuous_fst
  · intro t z
    have hcz : Continuous fun r : ℝ => coeff u (r, z) := by
      have h1 : Continuous fun r : ℝ => ((r, z) : V) := by fun_prop
      exact hc.comp h1
    exact intervalIntegral.integral_hasDerivAt_right (hcz.intervalIntegrable _ _)
      (hcz.stronglyMeasurableAtFilter _ _) hcz.continuousAt
  · simp [F, H]
