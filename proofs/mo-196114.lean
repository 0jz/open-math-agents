import OMAStatements.S_mo_196114
import Mathlib

namespace OMA.W202

open Filter Topology ContinuousLinearMap

theorem hasD (p : Fin 4 → ℂ) :
    HasFDerivAt OMA.S_mo_196114.g
      (((2 : ℕ) • p 0 ^ (2 - 1)) • proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0 +
        ((4 : ℕ) • p 1 ^ (4 - 1)) • proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 1 +
        ((4 : ℕ) • p 2 ^ (4 - 1)) • proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 2 +
        ((3 : ℕ) • p 3 ^ (3 - 1)) • proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 3) p := by
  have h0 := (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 4 => ℂ) 0 p).pow 2
  have h1 := (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 4 => ℂ) 1 p).pow 4
  have h2 := (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 4 => ℂ) 2 p).pow 4
  have h3 := (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 4 => ℂ) 3 p).pow 3
  exact ((h0.add h1).add h2).add h3

theorem dval (p : Fin 4 → ℂ) :
    fderiv ℂ OMA.S_mo_196114.g p (Pi.single 0 1) = 2 * p 0 ∧
    fderiv ℂ OMA.S_mo_196114.g p (Pi.single 1 1) = 4 * p 1 ^ 3 ∧
    fderiv ℂ OMA.S_mo_196114.g p (Pi.single 2 1) = 4 * p 2 ^ 3 ∧
    fderiv ℂ OMA.S_mo_196114.g p (Pi.single 3 1) = 3 * p 3 ^ 2 := by
  rw [(hasD p).fderiv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

theorem limzero (φ : ℂ → ℂ) (hc : ContinuousAt φ 0)
    (he : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ≠ 0 → φ ζ = 0) : φ 0 = 0 := by
  have h1 : Tendsto φ (𝓝[≠] (0 : ℂ)) (𝓝 (φ 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto φ (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [nhdsWithin_le_nhds he, self_mem_nhdsWithin] with ζ hζ hne
    exact (hζ hne).symm
  exact tendsto_nhds_unique h1 h2

theorem factor (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) :
    AnalyticAt ℂ (dslope u 0) 0 ∧ ∀ ζ, u ζ = u 0 + ζ * dslope u 0 ζ := by
  obtain ⟨P, hP⟩ := hu
  refine ⟨hP.has_fpower_series_dslope_fslope.analyticAt, fun ζ => ?_⟩
  have := sub_smul_dslope u 0 ζ
  simp only [sub_zero, smul_eq_mul] at this
  rw [this]; ring

end OMA.W202

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_196114.main := by
  have gp : ∀ p : Fin 4 → ℂ, OMA.S_mo_196114.g p = p 0 ^ 2 + p 1 ^ 4 + p 2 ^ 4 + p 3 ^ 3 :=
    fun p => rfl
  have d0 : fderiv ℂ OMA.S_mo_196114.g 0 = 0 := by
    ext v
    rw [(OMA.W202.hasD 0).fderiv]
    norm_num
  refine ⟨by simp [gp], d0, ?_, ?_, ?_⟩
  · intro p _ hp
    have e : ∀ i, fderiv ℂ OMA.S_mo_196114.g p (Pi.single i 1) = 0 := by
      intro i; rw [hp]; rfl
    obtain ⟨d1, d2, d3, d4⟩ := OMA.W202.dval p
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    rw [d1] at e0
    rw [d2] at e1
    rw [d3] at e2
    rw [d4] at e3
    have q0 : p 0 = 0 := by simpa using e0
    have q1 : p 1 = 0 := by simpa using e1
    have q2 : p 2 = 0 := by simpa using e2
    have q3 : p 3 = 0 := by simpa using e3
    funext i
    fin_cases i
    exacts [q0, q1, q2, q3]
  · intro t
    refine ⟨fun _ => t, ?_, rfl⟩
    show fderiv ℂ OMA.S_mo_196114.g 0 _ = 0
    rw [d0]; rfl
  · rintro ⟨f, hf, hf0, hev⟩
    have hx := analyticAt_pi_iff.1 hf 0
    have hy := analyticAt_pi_iff.1 hf 1
    have hz := analyticAt_pi_iff.1 hf 2
    have f00 : f 0 0 = 0 := by rw [hf0]; rfl
    have f01 : f 0 1 = 0 := by rw [hf0]; rfl
    have f02 : f 0 2 = 0 := by rw [hf0]; rfl
    obtain ⟨ha, hxa⟩ := OMA.W202.factor _ hx
    obtain ⟨hb, hyb⟩ := OMA.W202.factor _ hy
    obtain ⟨hc, hzc⟩ := OMA.W202.factor _ hz
    set a := dslope (fun ζ => f ζ 0) 0
    set b := dslope (fun ζ => f ζ 1) 0
    set c := dslope (fun ζ => f ζ 2) 0
    obtain ⟨ha2, haa⟩ := OMA.W202.factor _ ha
    set a2 := dslope a 0
    simp only [f00, f01, f02, zero_add] at hxa hyb hzc
    have heq : ∀ᶠ ζ in 𝓝 (0 : ℂ),
        ζ ^ 2 * a ζ ^ 2 + ζ ^ 4 * (b ζ ^ 4 + c ζ ^ 4) + ζ ^ 3 = 0 := by
      filter_upwards [hev] with ζ ⟨h1, h2⟩
      rw [gp] at h1
      have h3 : f ζ 3 = ζ := h2
      rw [hxa ζ, hyb ζ, hzc ζ, h3] at h1
      linear_combination h1
    have A0 : a 0 = 0 := by
      have := OMA.W202.limzero (fun ζ => (a 0 + ζ * a2 ζ) ^ 2 + ζ ^ 2 * (b ζ ^ 4 + c ζ ^ 4) + ζ)
        (by
          have := ha2.continuousAt
          have := hb.continuousAt
          have := hc.continuousAt
          fun_prop)
        (by
          filter_upwards [heq] with ζ hζ hne
          rw [haa ζ] at hζ
          have : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hne
          apply mul_left_cancel₀ this
          linear_combination hζ)
      simpa using this
    have := OMA.W202.limzero (fun ζ => ζ * (a2 ζ ^ 2 + b ζ ^ 4 + c ζ ^ 4) + 1)
      (by
        have := ha2.continuousAt
        have := hb.continuousAt
        have := hc.continuousAt
        fun_prop)
      (by
        filter_upwards [heq] with ζ hζ hne
        rw [haa ζ, A0] at hζ
        have : ζ ^ 3 ≠ 0 := pow_ne_zero 3 hne
        apply mul_left_cancel₀ this
        linear_combination hζ)
    simp at this
