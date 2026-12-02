import OMAStatements.S_mo_397788
import Mathlib

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_397788.main := by
  intro Ω m0 μ hμ ℱ X p hp hp' hsub hX
  constructor
  · rintro ⟨Y, hY, hconv⟩
    refine ⟨fun k => (hX k).1, unifIntegrable_of_tendsto_Lp hp hp' hX hY hconv, ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hconv.eventually (gt_mem_nhds zero_lt_one))
    set C : ENNReal := (∑ k ∈ Finset.range N, eLpNorm (X k) p μ) + (1 + eLpNorm Y p μ) with hCdef
    have hCtop : C ≠ ⊤ := by
      refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hY.eLpNorm_lt_top.ne⟩⟩
      exact ENNReal.sum_ne_top.2 fun k _ => (hX k).eLpNorm_lt_top.ne
    refine ⟨C.toNNReal, fun k => ?_⟩
    rw [ENNReal.coe_toNNReal hCtop]
    by_cases hk : k < N
    · refine le_trans ?_ le_self_add
      exact Finset.single_le_sum (f := fun k => eLpNorm (X k) p μ) (fun _ _ => bot_le)
        (Finset.mem_range.2 hk)
    · refine le_trans ?_ le_add_self
      have h1 : X k = (X k - Y) + Y := by abel
      calc eLpNorm (X k) p μ = eLpNorm ((X k - Y) + Y) p μ := by rw [← h1]
        _ ≤ eLpNorm (X k - Y) p μ + eLpNorm Y p μ :=
            eLpNorm_add_le ((hX k).1.sub hY.1) hY.1 hp
        _ ≤ 1 + eLpNorm Y p μ := by
            gcongr
            exact (hN k (not_lt.1 hk)).le
  · rintro ⟨hmeas, hunif, C, hC⟩
    have h1 : ∀ n, eLpNorm (X n) 1 μ ≤ C := fun n =>
      (eLpNorm_le_eLpNorm_of_exponent_le hp (hmeas n)).trans (hC n)
    refine ⟨ℱ.limitProcess X μ, hsub.memLp_limitProcess hC, ?_⟩
    exact tendsto_Lp_finite_of_tendsto_ae hp hp' hmeas (hsub.memLp_limitProcess hC) hunif
      (hsub.ae_tendsto_limitProcess h1)
