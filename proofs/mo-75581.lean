import OMAStatements.S_mo_75581

open Filter Topology

namespace OMA.P_mo_75581
open OMA.S_mo_75581

lemma fac {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (h0 : φ 0 = 0) :
    AnalyticAt ℂ (dslope φ 0) 0 ∧ ∀ t, φ t = t * dslope φ 0 t := by
  obtain ⟨p, hp⟩ := hφ
  refine ⟨⟨_, hp.has_fpower_series_dslope_fslope⟩, fun t => ?_⟩
  have := sub_smul_dslope φ 0 t
  simp only [sub_zero, smul_eq_mul, h0] at this
  exact this.symm

lemma lim_eq {F G : ℂ → ℂ} (hF : ContinuousAt F 0) (hG : ContinuousAt G 0)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), F t = G t) : F 0 = G 0 :=
  tendsto_nhds_unique (hF.tendsto.mono_left nhdsWithin_le_nhds)
    ((hG.tendsto.mono_left nhdsWithin_le_nhds).congr' (h.mono fun _ h => h.symm))

lemma one_d {φ ψ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (hψ : AnalyticAt ℂ ψ 0) (h0 : φ 0 = 0)
    (h1 : ψ 0 = 0) (a b : ℂ) (h : ∀ᶠ t in 𝓝 0, φ t * ψ t = a * t ^ 2 + b * t ^ 3) :
    deriv φ 0 * deriv ψ 0 = a ∧ (deriv φ 0 = 0 → deriv ψ 0 = 0 → b = 0) := by
  obtain ⟨hP, eP⟩ := fac hφ h0
  obtain ⟨hQ, eQ⟩ := fac hψ h1
  have h' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), dslope φ 0 t * dslope ψ 0 t = a + b * t := by
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with t ht htne
    rw [eP t, eQ t] at ht
    have : t ^ 2 ≠ 0 := pow_ne_zero 2 htne
    apply mul_left_cancel₀ this; linear_combination ht
  have hA : deriv φ 0 * deriv ψ 0 = a := by
    have := lim_eq (hP.continuousAt.mul hQ.continuousAt)
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) h'
    simpa [dslope_same] using this
  refine ⟨hA, fun hd1 hd2 => ?_⟩
  have hP0 : dslope φ 0 0 = 0 := by rw [dslope_same]; exact hd1
  have hQ0 : dslope ψ 0 0 = 0 := by rw [dslope_same]; exact hd2
  obtain ⟨hP', eP'⟩ := fac hP hP0
  obtain ⟨hQ', eQ'⟩ := fac hQ hQ0
  have ha : a = 0 := by rw [← hA, hd1, zero_mul]
  have h'' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t * (dslope (dslope φ 0) 0 t * dslope (dslope ψ 0) 0 t) = b := by
    filter_upwards [h', self_mem_nhdsWithin] with t ht htne
    rw [eP' t, eQ' t, ha] at ht
    apply mul_left_cancel₀ (htne : t ≠ 0); linear_combination ht
  have := lim_eq (continuousAt_id.mul (hP'.continuousAt.mul hQ'.continuousAt))
    continuousAt_const h''
  simpa using this.symm

lemma hc (i : Fin 3) (x : Fin 3 → ℂ) : AnalyticAt ℂ (fun p : Fin 3 → ℂ => p i) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticAt x

noncomputable def f : (Fin 3 → ℂ) → ℂ := fun p => p 0 ^ 2 - p 1 ^ 2 * p 2

lemma irred0 : IrredGerm f 0 := by
  refine ⟨by simp [f], ?_⟩
  rintro ⟨g, h, hg, hh, hg0, hh0, hfgh⟩
  have key : ∀ v : Fin 3 → ℂ, fderiv ℂ g 0 v * fderiv ℂ h 0 v = v 0 ^ 2 ∧
      (fderiv ℂ g 0 v = 0 → fderiv ℂ h 0 v = 0 → -(v 1 ^ 2 * v 2) = 0) := by
    intro v
    have hl : AnalyticAt ℂ (fun t : ℂ => t • v) 0 := by fun_prop
    have hv0 : (fun t : ℂ => t • v) 0 = 0 := by simp
    have hφ : AnalyticAt ℂ (fun t : ℂ => g (t • v)) 0 := by
      exact hg.comp_of_eq hl hv0
    have hψ : AnalyticAt ℂ (fun t : ℂ => h (t • v)) 0 := by
      exact hh.comp_of_eq hl hv0
    have hd : ∀ G : (Fin 3 → ℂ) → ℂ, AnalyticAt ℂ G 0 →
        deriv (fun t : ℂ => G (t • v)) 0 = fderiv ℂ G 0 v := by
      intro G hG
      have h1 : HasDerivAt (fun t : ℂ => t • v) ((1 : ℂ) • v) 0 := (hasDerivAt_id 0).smul_const v
      have h2 : HasFDerivAt G (fderiv ℂ G 0) ((fun t : ℂ => t • v) 0) := by
        rw [hv0]; exact hG.differentiableAt.hasFDerivAt
      simpa [Function.comp_def] using (h2.comp_hasDerivAt (0 : ℂ) h1).deriv
    have ht : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by
      simpa using hl.continuousAt.tendsto
    have hev : ∀ᶠ t in 𝓝 (0 : ℂ), g (t • v) * h (t • v) =
        v 0 ^ 2 * t ^ 2 + (-(v 1 ^ 2 * v 2)) * t ^ 3 := by
      filter_upwards [hfgh.comp_tendsto ht] with t htt
      simp only [Function.comp_apply, Pi.mul_apply] at htt
      rw [← htt]; simp [f]; ring
    have := one_d hφ hψ (by simpa using hg0) (by simpa using hh0) _ _ hev
    rw [hd g hg, hd h hh] at this
    exact this
  obtain ⟨k1, -⟩ := key ![1, 0, 0]
  obtain ⟨k2, k2'⟩ := key ![0, 1, 1]
  obtain ⟨k3, -⟩ := key ![1, 1, 1]
  obtain ⟨k4, -⟩ := key ![1, -1, -1]
  have e3 : (![1, 1, 1] : Fin 3 → ℂ) = ![1, 0, 0] + ![0, 1, 1] := by
    ext i; fin_cases i <;> simp
  have e4 : (![1, -1, -1] : Fin 3 → ℂ) = ![1, 0, 0] - ![0, 1, 1] := by
    ext i; fin_cases i <;> simp
  rw [e3, map_add, map_add] at k3
  rw [e4, map_sub, map_sub] at k4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Pi.add_apply, Pi.sub_apply] at k1 k2 k2' k3 k4
  set A := fderiv ℂ g 0 ![1, 0, 0]
  set B := fderiv ℂ h 0 ![1, 0, 0]
  set C := fderiv ℂ g 0 ![0, 1, 1]
  set D := fderiv ℂ h 0 ![0, 1, 1]
  have hAB : A * B = 1 := by simpa using k1
  have hCD : C * D = 0 := by simpa using k2
  have hlin : A * D + C * B = 0 := by
    have k3' : (A + C) * (B + D) = 1 := by simpa using k3
    have k4' : (A - C) * (B - D) = 1 := by simpa using k4
    linear_combination (k3' - k4') / 2
  have hA : A ≠ 0 := left_ne_zero_of_mul_eq_one hAB
  have hB : B ≠ 0 := right_ne_zero_of_mul_eq_one hAB
  have hC0 : C = 0 ∧ D = 0 := by
    rcases mul_eq_zero.1 hCD with hC | hD
    · refine ⟨hC, ?_⟩
      rw [hC, zero_mul, add_zero] at hlin
      exact (mul_eq_zero.1 hlin).resolve_left hA
    · refine ⟨?_, hD⟩
      rw [hD, mul_zero, zero_add] at hlin
      exact (mul_eq_zero.1 hlin).resolve_right hB
  have := k2' hC0.1 hC0.2
  norm_num at this

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_75581.main) := by
  intro H
  have hf : AnalyticAt ℂ f 0 := ((hc 0 0).pow 2).sub (((hc 1 0).pow 2).mul (hc 2 0))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (H 3 f hf irred0)
  set ε : ℝ := δ / 2
  have hε : 0 < ε := by positivity
  set z : Fin 3 → ℂ := ![0, 0, (ε : ℂ)]
  have hz : dist z 0 < δ := by
    rw [dist_zero_right, pi_norm_lt_iff hδ]
    intro i; fin_cases i <;> simp [z, ε, abs_of_pos hδ] <;> linarith
  have hfz : f z = 0 := by simp [f, z]
  obtain ⟨-, hirr⟩ := hball hz hfz
  have hslit : (fun p : Fin 3 → ℂ => p 2) z ∈ Complex.slitPlane := by
    simp [z, Complex.slitPlane, hε]
  have hs : AnalyticAt ℂ (fun p : Fin 3 → ℂ => p 2 ^ (2⁻¹ : ℂ)) z :=
    AnalyticAt.cpow (hc 2 z) analyticAt_const hslit
  refine hirr ⟨fun p => p 0 - p 1 * p 2 ^ (2⁻¹ : ℂ), fun p => p 0 + p 1 * p 2 ^ (2⁻¹ : ℂ),
    (hc 0 z).sub ((hc 1 z).mul hs), (hc 0 z).add ((hc 1 z).mul hs), by simp [z], by simp [z], Eventually.of_forall fun p => ?_⟩
  have : (p 2 ^ (2⁻¹ : ℂ)) ^ 2 = p 2 := Complex.cpow_ofNat_inv_pow _ 2
  show p 0 ^ 2 - p 1 ^ 2 * p 2 = (p 0 - p 1 * p 2 ^ (2⁻¹ : ℂ)) * (p 0 + p 1 * p 2 ^ (2⁻¹ : ℂ))
  linear_combination (p 1 ^ 2) * this

end OMA.P_mo_75581

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75581.main) := OMA.P_mo_75581.disproof_aux
