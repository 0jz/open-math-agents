import OMAStatements.S_mo_489163
import Mathlib

namespace OMA.W489163

open MeasureTheory ProbabilityTheory

theorem ae_eq_of_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M S : Ω → ℝ) (h : IdentDistrib M S μ μ) (hle : ∀ᵐ ω ∂μ, S ω ≤ M ω) : S =ᵐ[μ] M := by
  have hM := h.aemeasurable_fst
  have hS := h.aemeasurable_snd
  have hc := h.comp Real.measurable_arctan
  have hint : ∫ ω, Real.arctan (M ω) ∂μ = ∫ ω, Real.arctan (S ω) ∂μ := hc.integral_eq
  have bd : ∀ x : ℝ, ‖Real.arctan x‖ ≤ Real.pi / 2 := fun x => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Real.arctan_lt_pi_div_two x, Real.neg_pi_div_two_lt_arctan x]
  have iA : Integrable (fun ω => Real.arctan (M ω)) μ :=
    Integrable.of_bound (Real.measurable_arctan.comp_aemeasurable hM).aestronglyMeasurable
      (Real.pi / 2) (ae_of_all _ fun ω => bd _)
  have iB : Integrable (fun ω => Real.arctan (S ω)) μ :=
    Integrable.of_bound (Real.measurable_arctan.comp_aemeasurable hS).aestronglyMeasurable
      (Real.pi / 2) (ae_of_all _ fun ω => bd _)
  have h0 : ∫ ω, (Real.arctan (M ω) - Real.arctan (S ω)) ∂μ = 0 := by
    rw [integral_sub iA iB, hint, sub_self]
  have hnn : (0 : Ω → ℝ) ≤ᵐ[μ] fun ω => Real.arctan (M ω) - Real.arctan (S ω) :=
    hle.mono fun ω hω => sub_nonneg.2 (Real.arctan_strictMono.monotone hω)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (iA.sub iB)).1 h0
  filter_upwards [hz] with ω hω
  have : Real.arctan (M ω) = Real.arctan (S ω) := by
    have := hω; simp only [Pi.zero_apply] at this; linarith
  exact (Real.arctan_injective this).symm

end OMA.W489163

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_489163.main := by
  intro Ω _ μ _ X Y a b ha hb hnn hid hab
  have hle : ∀ᵐ ω ∂μ, a * X ω + b * Y ω ≤ max (X ω) (Y ω) := by
    filter_upwards [hnn] with ω ⟨hx, hy⟩
    have h1 := le_max_left (X ω) (Y ω)
    have h2 := le_max_right (X ω) (Y ω)
    have h3 : 0 ≤ max (X ω) (Y ω) := le_trans hx h1
    nlinarith
  have heq := OMA.W489163.ae_eq_of_le μ _ _ hid hle
  refine ⟨?_, fun hlt => ?_⟩
  · filter_upwards [heq, hnn] with ω h ⟨hx, hy⟩
    rcases le_total (X ω) (Y ω) with hxy | hxy
    · rw [max_eq_right hxy] at h
      nlinarith
    · rw [max_eq_left hxy] at h
      nlinarith
  · filter_upwards [heq, hnn] with ω h ⟨hx, hy⟩
    show X ω = 0
    rcases le_total (X ω) (Y ω) with hxy | hxy
    · rw [max_eq_right hxy] at h
      nlinarith
    · rw [max_eq_left hxy] at h
      nlinarith
