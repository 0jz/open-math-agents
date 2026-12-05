import OMAStatements.S_arxiv_2302_12229
import Mathlib

open ProbabilityTheory MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_12229.main := by
  intro Ω _ μ _ Y hfinite
  have h0 : complexMGF Y μ 0 = 1 := by
    simp [complexMGF]
  have hmem : (0 : ℂ) ∈ {z : ℂ | z.re ∈ interior (integrableExpSet Y μ)} := by
    show (0 : ℂ).re ∈ interior (integrableExpSet Y μ)
    simpa using hfinite
  have hS : IsOpen {z : ℂ | z.re ∈ interior (integrableExpSet Y μ)} :=
    isOpen_interior.preimage Complex.continuous_re
  have hA : AnalyticAt ℂ (complexMGF Y μ) 0 := analyticAt_complexMGF hmem
  have hev : ∀ᶠ z in nhds (0 : ℂ), z ∈ {z : ℂ | z.re ∈ interior (integrableExpSet Y μ)} ∧
      complexMGF Y μ z ∈ Complex.slitPlane := by
    refine (hS.eventually_mem hmem).and ?_
    refine hA.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)
    rw [h0]
    exact Complex.one_mem_slitPlane
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hAn : AnalyticOnNhd ℂ (OMA.S_arxiv_2302_12229.complexCGF Y μ) (Metric.ball 0 ε) := by
    intro z hz
    exact (analyticAt_complexMGF (hball z hz).1).clog (hball z hz).2
  refine ⟨ε, hε, hAn, fun z hz => ?_⟩
  have hT := Complex.hasSum_taylorSeries_on_ball hAn.differentiableOn hz
  have hzero : OMA.S_arxiv_2302_12229.complexCGF Y μ 0 = 0 := by
    simp [OMA.S_arxiv_2302_12229.complexCGF, h0]
  have h1 := (hasSum_nat_add_iff' 1).2 hT
  have e6 : ∑ i ∈ Finset.range 1, ((i.factorial : ℕ) : ℂ)⁻¹ • (z - 0) ^ i •
      iteratedDeriv i (OMA.S_arxiv_2302_12229.complexCGF Y μ) 0 = 0 := by
    simp [hzero]
  rw [e6] at h1
  simp only [sub_zero] at h1
  have key : ∀ n : ℕ, iteratedDeriv (n + 1) (OMA.S_arxiv_2302_12229.complexCGF Y μ) 0 /
      ((n + 1).factorial : ℂ) * z ^ (n + 1) = (((n + 1).factorial : ℕ) : ℂ)⁻¹ • z ^ (n + 1) •
      iteratedDeriv (n + 1) (OMA.S_arxiv_2302_12229.complexCGF Y μ) 0 := by
    intro n
    simp only [smul_eq_mul]
    ring
  simp only [key]
  exact h1
