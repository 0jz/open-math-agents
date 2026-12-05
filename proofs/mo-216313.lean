import OMAStatements.S_mo_216313
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_216313.main := by
  intro Ω E _ μ _ _ _ _ _ u Sol hu h1 h2 h3
  classical
  have key : ∀ᵐ w ∂μ, ∃ x, Sol w x ∧ Tendsto (fun n => u n w) atTop (𝓝 x) := by
    filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
    obtain ⟨r, hr, x, hx⟩ := hw1 id strictMono_id
    have hSx : Sol w x := hw2 r x hr hx
    refine ⟨x, hSx, ?_⟩
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨φ, hφ, hnφ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨r', hr', y, hy⟩ := hw1 (ns ∘ φ) hnφ
    have hSy : Sol w y := hw2 ((ns ∘ φ) ∘ r') y (hnφ.comp hr') hy
    have hxy : y = x := hw3 y x hSy hSx
    subst hxy
    exact ⟨φ ∘ r', hy⟩
  let U : Ω → E := fun w =>
    if h : ∃ x, Tendsto (fun n => u n w) atTop (𝓝 x) then h.choose else Classical.arbitrary E
  have hU : ∀ᵐ w ∂μ, Sol w (U w) ∧ Tendsto (fun n => u n w) atTop (𝓝 (U w)) := by
    filter_upwards [key] with w hw
    obtain ⟨x, hSx, hx⟩ := hw
    have hex : ∃ x, Tendsto (fun n => u n w) atTop (𝓝 x) := ⟨x, hx⟩
    have hUw : U w = hex.choose := dif_pos hex
    have hlim : Tendsto (fun n => u n w) atTop (𝓝 (U w)) := by
      rw [hUw]
      exact hex.choose_spec
    have hUx : U w = x := tendsto_nhds_unique hlim hx
    refine ⟨?_, hlim⟩
    rw [hUx]
    exact hSx
  refine ⟨U, ?_, hU⟩
  exact aemeasurable_of_tendsto_metrizable_ae' (fun n => (hu n).aemeasurable)
    (hU.mono fun w hw => hw.2)
