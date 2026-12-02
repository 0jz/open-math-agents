import OMAStatements.S_mo_92533
import Mathlib
open MeasureTheory OMA.S_mo_92533

private lemma rot_eq (R : Rot 1) : R = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i; fin_cases j
  have h := R.property
  change _ ∧ _ at h
  simpa [Matrix.det_fin_one] using h.2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92533.main) := by
  classical
  intro H
  let μ := Measure.dirac (1 : Rot 1)
  letI : μ.IsMulLeftInvariant := ⟨by intro g; rw [rot_eq g]; simp⟩
  let g : V 1 → ℂ := (Metric.closedBall 0 1).indicator (fun _ => 1)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne)
  let f : V 1 → ℂ := fun x => g (x + 3) - g x
  have hs := hg.comp_add_right (3 : V 1)
  have hf : Integrable f := hs.sub hg
  have hn := H 1 (by decide) μ f hf (by
    intro ε he
    refine ⟨1, fun _ => 1, fun _ => 0, ?_⟩
    have hr (x : V 1) (R : Rot 1) : f ((R : Matrix _ _ ℝ).mulVec x) = f x := by rw [rot_eq R]; change f ((1 : Matrix _ _ ℝ).mulVec x) = _; simp
    simpa [radial, hr] using he) 0
  apply hn
  simp [OMA.S_mo_92533.fourier, f, integral_sub hs hg, integral_add_right_eq_self]
