import OMAStatements.S_mo_146421
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_146421.main := by
  intro μ _ Ω _ P _ C Z hC hZ h0 hstep hlim g hg hg1
  have key : ∀ (n : ℕ) (f : OMA.S_mo_146421.S → ENNReal),
      ∫⁻ ω, f (C n ω) ∂P = ((OMA.S_mo_146421.step μ)^[n] f) (1, 1) := by
    intro n
    induction n with
    | zero =>
      intro f
      have h : ∫⁻ ω, f (C 0 ω) ∂P = ∫⁻ _ω, f (1, 1) ∂P :=
        lintegral_congr_ae (h0.mono fun ω hω => congrArg f hω)
      rw [h, lintegral_const, measure_univ, mul_one]
      rfl
    | succ n ih =>
      intro f
      rw [hstep n f, ih, Function.iterate_succ_apply]
  have hfun : (fun n => ((OMA.S_mo_146421.step μ)^[n] (g ∘ OMA.S_mo_146421.frac)) (1, 1))
      = fun n => ∫⁻ ω, g (OMA.S_mo_146421.frac (C n ω)) ∂P := by
    funext n
    rw [← key n]
    rfl
  rw [hfun]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) ?_ ?_ ?_ ?_
  · intro n
    have hfrac : Measurable OMA.S_mo_146421.frac := Measurable.of_discrete
    exact hg.measurable.comp (hfrac.comp (hC n))
  · intro n
    exact Eventually.of_forall fun ω => hg1 _
  · simp
  · filter_upwards [hlim] with ω hω
    exact (hg.tendsto _).comp hω
