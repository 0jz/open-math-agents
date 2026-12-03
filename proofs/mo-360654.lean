import OMAStatements.S_mo_360654
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360654.main := by
  intro 𝕜 _ X _ _ _ _ U hU ε hε
  have : ProperSpace U := FiniteDimensional.proper 𝕜 U
  set δ : ℝ := ε / (1 + ε) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨t, hts, htf, hcov⟩ := (isCompact_sphere (0 : U) 1).finite_cover_balls hδ0
  have hg : ∀ x : U, ∃ g : X →L[𝕜] 𝕜, ‖g‖ ≤ 1 ∧ g (x : X) = ‖(x : X)‖ :=
    fun x => exists_dual_vector'' 𝕜 (x : X)
  choose g hg1 hg2 using hg
  have : Finite t := htf.to_subtype
  let L : X →ₗ[𝕜] (t → 𝕜) := LinearMap.pi (fun x : t => (g x.1).toLinearMap)
  have hgle : ∀ (x : U) (y : X), ‖g x y‖ ≤ ‖y‖ := by
    intro x y
    calc ‖g x y‖ ≤ ‖g x‖ * ‖y‖ := (g x).le_opNorm y
      _ ≤ 1 * ‖y‖ := by gcongr; exact hg1 x
      _ = ‖y‖ := one_mul _
  have key : ∀ u ∈ U, ∀ v ∈ LinearMap.ker L, ‖u‖ ≤ (1 + ε) * ‖u + v‖ := by
    intro u hu v hv
    by_cases h0 : u = 0
    · subst h0
      have : 0 ≤ (1 + ε) * ‖v‖ := by positivity
      simpa using this
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr h0
    let w : U := ⟨((‖u‖⁻¹ : ℝ) : 𝕜) • u, U.smul_mem _ hu⟩
    have hwn : ‖(w : X)‖ = 1 := by
      simp only [w, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm]
      field_simp
    have hw : w ∈ Metric.sphere (0 : U) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact hwn
    obtain ⟨x, hx, hxw⟩ := Set.mem_iUnion₂.mp (hcov hw)
    have hxs : ‖(x : X)‖ = 1 := by
      have := hts hx
      rw [mem_sphere_zero_iff_norm] at this
      exact this
    have hLv : g x v = 0 := by
      have := congrFun (LinearMap.mem_ker.mp hv) ⟨x, hx⟩
      simpa [L] using this
    have hd : ‖(x : X) - (w : X)‖ < δ := by
      have := Metric.mem_ball.mp hxw
      rw [dist_comm, dist_eq_norm] at this
      exact this
    have h1 : 1 - δ ≤ ‖g x (w : X)‖ := by
      have e : g x (w : X) = g x (x : X) - g x ((x : X) - (w : X)) := by
        rw [map_sub]; ring
      have a1 : ‖g x (x : X)‖ = 1 := by rw [hg2 x, hxs]; simp
      have a2 : ‖g x ((x : X) - (w : X))‖ ≤ ‖(x : X) - (w : X)‖ := hgle x _
      have a3 := norm_sub_norm_le (g x (x : X)) (g x ((x : X) - (w : X)))
      rw [e]
      linarith
    have hu' : u = ((‖u‖ : ℝ) : 𝕜) • (w : X) := by
      simp only [w, smul_smul]
      rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hn.ne']
      simp
    have h2 : g x (u + v) = ((‖u‖ : ℝ) : 𝕜) * g x (w : X) := by
      rw [map_add, hLv, add_zero]
      conv_lhs => rw [hu']
      rw [map_smul, smul_eq_mul]
    have h3 : ‖u‖ * ‖g x (w : X)‖ ≤ ‖u + v‖ := by
      have := hgle x (u + v)
      rw [h2, norm_mul, RCLike.norm_ofReal, abs_norm] at this
      exact this
    have h4 : ‖u‖ * (1 - δ) ≤ ‖u + v‖ := le_trans (by gcongr) h3
    have h5 : (1 + ε) * (1 - δ) = 1 := by
      rw [hδ]; field_simp; ring
    calc ‖u‖ = (1 + ε) * (‖u‖ * (1 - δ)) := by rw [mul_left_comm, h5, mul_one]
      _ ≤ (1 + ε) * ‖u + v‖ := by gcongr
  refine ⟨LinearMap.ker L, ?_, ?_, key⟩
  · exact L.quotKerEquivRange.symm.finiteDimensional
  · rw [eq_bot_iff]
    rintro u ⟨hu, hv⟩
    have := key u hu (-u) (neg_mem hv)
    simp only [add_neg_cancel, norm_zero, mul_zero] at this
    simpa using this
