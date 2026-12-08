import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Matrix MeasureTheory Set Function
open scoped MeasureTheory Topology BigOperators Classical Matrix.Norms.L2Operator
open Metric Bornology

-- Credit: @JingyuanZhao

/-!
# Three-conjunct split of the non-free pillar R2.H2.R1.H4

The non-free pillar `R2.H2.R1.H4` asks, given a hierarchy `T` that already has
the Wilson convergence, the Wightman reconstruction and the operator-product
expansion, to complete it to the full `T.Properties order`.  The only missing
field is `T.TraceTest`, whose four conjuncts are: the centered-vacuum trace,
the positive coefficient `amplitudePositive` (discharged by the engine in
reduction `R1.H2.R2`), the short-distance limit, and the Wick-exclusion.
This reduction isolates the open content into three named sub-pillars:

* `H1` the centered-vacuum conjunct;
* `H2` the short-distance-limit conjunct;
* `H3` the Wick-exclusion conjunct.

The reassembly `main : H1 → H2 → H3 → R2.H2.R1.H4.H4` is provable by the
kernel: it discharges the closed `amplitudePositive` engine and assembles
`T.TraceTest`, hence `T.Properties order`.  The three hypotheses are left
open, matching the genuinely open content of the Clay problem.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1

/-- The centered-vacuum conjunct of `T.TraceTest`. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion ∧
        (∀ f : TestFunction,
           inner ℂ T.theory.fields.vacuum.1
             (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0)

/-- The short-distance-limit conjunct of `T.TraceTest`. -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion ∧
        (∀ f : TestFunction,
           inner ℂ T.theory.fields.vacuum.1
             (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0)) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion ∧
        (∀ f : TestFunction,
           inner ℂ T.theory.fields.vacuum.1
             (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0) ∧
        Filter.Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r)
          (𝓝[>] 0)
          (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))

/-- The Wick-exclusion conjunct of `T.TraceTest`. -/
def H3 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion ∧
        (∀ f : TestFunction,
           inner ℂ T.theory.fields.vacuum.1
             (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0) ∧
        Filter.Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r)
          (𝓝[>] 0)
          (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion ∧
        (∀ f : TestFunction,
           inner ℂ T.theory.fields.vacuum.1
             (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0) ∧
        Filter.Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r)
          (𝓝[>] 0)
          (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ)) ∧
        (∀ (terms : List (ℂ × Hierarchy.Track)),
           ¬ T.traceTwo =ᶠ[𝓝[>] 0] Hierarchy.wickProfile terms)

/-- The three open conjuncts, together with the closed `amplitudePositive`
    engine, reassemble the non-free pillar `R2.H2.R1.H4`.  Provable by the
    kernel; no `sorry`. -/
theorem main : H1 → H2 → H3 →
  OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1.H4 := by
  intro h1 h2 h3 g hn hg hreg
  have a1 := h1 g hn hg hreg
  have a2 := h2 g hn hg a1
  have a3 := h3 g hn hg a2
  rcases a3 with ⟨C, hC, order, ho, T, hconv, hrec, hop, hc, hs, hx⟩
  have hamp : 0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 :=
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.amplitudePositive g hg
  have hTT : T.TraceTest := ⟨hc, hamp, hs, hx⟩
  have hP : T.Properties order := ⟨hconv, hrec, hop, hTT⟩
  exact ⟨C, hC, order, ho, T, hP⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1
-- CI retrigger 2026-12-08: no content change (prior run hit infra startup-failure window)
-- CI retrigger 2 (2026-12-08T05:32Z): no content change (prior run hit repo-wide startup-failure window)
