import OMAStatements.S_arxiv_2306_10633

open OMA.S_arxiv_2306_10633
open Real Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_10633.main := by
  have hd (s : ℝ) : HasDerivAt F (arctan s / (1 + s ^ 2) ^ ((3 : ℝ) / 2)) s := by
    have hp : 0 < 1 + s ^ 2 := by positivity
    have hq : 0 < √(1 + s ^ 2) := sqrt_pos.2 hp
    have hs : (√(1 + s ^ 2)) ^ 2 = 1 + s ^ 2 := sq_sqrt hp.le
    have hb : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add 1
    have hden := hb.sqrt hp.ne'
    have hnum := ((hasDerivAt_id s).mul (hasDerivAt_arctan s)).const_add 1
    have h := hnum.div hden hq.ne'
    have hr : (1 + s ^ 2) ^ ((3 : ℝ) / 2) = (1 + s ^ 2) * √(1 + s ^ 2) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, rpow_add hp, rpow_one, ← sqrt_eq_rpow]
    rw [hr]
    unfold F
    convert h using 1 <;> try rfl
    change arctan s / ((1 + s ^ 2) * √(1 + s ^ 2)) =
      ((1 * arctan s + s * (1 / (1 + s ^ 2))) * √(1 + s ^ 2) -
        (1 + s * arctan s) * (2 * s / (2 * √(1 + s ^ 2)))) / (√(1 + s ^ 2)) ^ 2
    rw [hs]
    field_simp [hp.ne', hq.ne']
    ring_nf
    nlinarith [congrArg (fun x : ℝ => x * (s + arctan s * (1 + s ^ 2))) hs]
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have ha : StrictAntiOn F (Iic 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic 0) hc.continuousOn
    intro x hx
    rw [(hd x).deriv]
    rw [interior_Iic] at hx
    exact div_neg_of_neg_of_pos (arctan_lt_zero.mpr hx) (by positivity)
  have hm : StrictMonoOn F (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuousOn
    intro x hx
    rw [(hd x).deriv]
    rw [interior_Ici] at hx
    exact div_pos (arctan_pos.mpr hx) (by positivity)
  have hz : F 0 = 1 := by simp [F]
  have hu (s : ℝ) (hs : 0 ≤ s) : F s ≤ π / 2 := by
    by_contra! hn
    let d := F s - π / 2
    have hdpos : 0 < d := sub_pos.mpr hn
    let t := s + 1 + 1 / d
    have hi : 0 < 1 / d := by positivity
    have ht : s ≤ t := by dsimp [t]; linarith
    have htpos : 0 < t := by dsimp [t]; linarith
    have hmon : F s ≤ F t := hm.monotoneOn hs htpos.le ht
    have hsq : t ≤ √(1 + t ^ 2) := le_sqrt_of_sq_le (by linarith)
    have hbound : F t ≤ π / 2 + 1 / t := by
      unfold F
      apply (div_le_iff₀ (sqrt_pos.2 (by positivity))).2
      have h1 : 0 ≤ π / 2 + 1 / t := by positivity
      have h2 := mul_le_mul_of_nonneg_left hsq h1
      have h3 := mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two t).le htpos.le
      have he : (π / 2 + 1 / t) * t = π / 2 * t + 1 := by
        field_simp
      rw [he] at h2
      linarith
    have hsmall : 1 / t < d := by
      apply (div_lt_iff₀ htpos).2
      have he : d * (1 / d) = 1 := by field_simp
      have hlt : 1 / d < t := by dsimp [t]; linarith
      have hh := mul_lt_mul_of_pos_left hlt hdpos
      linarith
    dsimp [d] at hsmall
    linarith
  refine ⟨hd, ha, hm, ?_⟩
  intro s
  by_cases hs : 0 ≤ s
  · exact ⟨hz ▸ hm.monotoneOn (show (0 : ℝ) ∈ Ici 0 from by simp) hs hs, hu s hs⟩
  · have hneg : s ≤ 0 := le_of_not_ge hs
    have he : F (-s) = F s := by simp [F, arctan_neg]
    exact ⟨hz ▸ ha.antitoneOn hneg (show (0 : ℝ) ∈ Iic 0 from by simp) hneg,
      he ▸ hu (-s) (neg_nonneg.mpr hneg)⟩
