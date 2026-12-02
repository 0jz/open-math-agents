import OMAStatements.S_mo_48026

open Real Finset OMA.S_mo_48026

theorem OMA.solution : type_of% @OMA.S_mo_48026.main := by
  intro m k a b ha hb hmk
  have hexist_unique : 0 < m → 0 < k → ∃! u : ℝ,
      0 < u ∧ odds b u = ∑ i, a i ∧ Maximizes (likelihood a b) u⁻¹ := by
    intro hm hk
    set A : ℝ := ∑ i, a i
    have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hA_pos : 0 < A := Finset.sum_pos (fun i _ => ha i) hm_ne
    have hterm_pos : ∀ (j : Fin k) {u : ℝ}, 0 < u → 0 < exp (b j * u) - 1 := by
      intro j u hu
      have h1 : 1 < exp (b j * u) := one_lt_exp_iff.mpr (mul_pos (hb j) hu)
      linarith
    have hterm_pos' : ∀ (j : Fin k) {u : ℝ}, 0 < u → 0 < 1 - exp (-b j * u) := by
      intro j u hu
      have h1 : exp (-b j * u) < 1 := exp_lt_one_iff.mpr (by nlinarith [hb j])
      linarith
    have hodds_anti : StrictAntiOn (odds b) (Set.Ioi 0) := by
      intro u₁ hu₁ u₂ hu₂ hlt
      apply Finset.sum_lt_sum_of_nonempty hk_ne
      intro j _
      have h1 : 0 < exp (b j * u₁) - 1 := hterm_pos j hu₁
      have h2 : exp (b j * u₁) - 1 < exp (b j * u₂) - 1 := by
        have : exp (b j * u₁) < exp (b j * u₂) :=
          exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt (hb j))
        linarith
      exact div_lt_div_of_pos_left (hb j) h1 h2
    have hodds_cont : ContinuousOn (odds b) (Set.Ioi 0) := by
      unfold odds
      refine continuousOn_finsetSum _ fun j _ => ?_
      refine continuousOn_const.div ?_ (fun u hu => ne_of_gt (hterm_pos j hu))
      exact ((continuous_const.mul continuous_id).rexp.sub continuous_const).continuousOn
    let j0 : Fin k := ⟨0, hk⟩
    let u₁ : ℝ := log (1 + b j0 / (2 * A)) / b j0
    have hu₁_pos : 0 < u₁ := by
      have hpos : 0 < b j0 / (2 * A) := div_pos (hb j0) (by linarith)
      exact div_pos (log_pos (by linarith)) (hb j0)
    have hodds_u₁ : A < odds b u₁ := by
      have harg_pos : 0 < 1 + b j0 / (2 * A) := by
        have : 0 < b j0 / (2 * A) := div_pos (hb j0) (by linarith)
        linarith
      have hterm0 : b j0 / (exp (b j0 * u₁) - 1) = 2 * A := by
        have hmul : b j0 * u₁ = log (1 + b j0 / (2 * A)) := by
          dsimp only [u₁]
          exact mul_div_cancel₀ _ (ne_of_gt (hb j0))
        rw [hmul, exp_log harg_pos]
        have hbj0 : b j0 ≠ 0 := ne_of_gt (hb j0)
        have hA_ne : A ≠ 0 := ne_of_gt hA_pos
        field_simp [hbj0, hA_ne]
        ring
      have hle : b j0 / (exp (b j0 * u₁) - 1) ≤ odds b u₁ := by
        unfold odds
        exact Finset.single_le_sum (fun j _ => le_of_lt (div_pos (hb j) (hterm_pos j hu₁_pos)))
          (Finset.mem_univ j0)
      linarith
    let u₂ : ℝ := u₁ + ((k : ℝ) + 1) / A
    have hu₁_lt_u₂ : u₁ < u₂ := by
      have : 0 < ((k : ℝ) + 1) / A := div_pos (by positivity) hA_pos
      dsimp only [u₂]
      linarith
    have hu₂_pos : 0 < u₂ := lt_trans hu₁_pos hu₁_lt_u₂
    have hodds_u₂ : odds b u₂ < A := by
      have hle : odds b u₂ ≤ (k : ℝ) / u₂ := by
        unfold odds
        calc ∑ j : Fin k, b j / (exp (b j * u₂) - 1)
            ≤ ∑ _j : Fin k, (1 : ℝ) / u₂ := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hexp : b j * u₂ ≤ exp (b j * u₂) - 1 := by
                linarith [add_one_le_exp (b j * u₂)]
              have h1 : b j / (exp (b j * u₂) - 1) ≤ b j / (b j * u₂) :=
                div_le_div_of_nonneg_left (le_of_lt (hb j)) (mul_pos (hb j) hu₂_pos) hexp
              have h2 : b j / (b j * u₂) = 1 / u₂ := by
                have hbj : b j ≠ 0 := ne_of_gt (hb j)
                field_simp
              linarith
          _ = (k : ℝ) / u₂ := by
              simp [div_eq_mul_inv]
      have hlt : (k : ℝ) / u₂ < A := by
        rw [div_lt_iff₀ hu₂_pos]
        have hgt : ((k : ℝ) + 1) / A < u₂ := by
          dsimp only [u₂]
          linarith
        have := (div_lt_iff₀ hA_pos).mp hgt
        linarith
      linarith
    have hcont_Icc : ContinuousOn (fun x => -odds b x) (Set.Icc u₁ u₂) :=
      hodds_cont.neg.mono fun x hx => lt_of_lt_of_le hu₁_pos hx.1
    have hmem : -A ∈ Set.Icc (-odds b u₁) (-odds b u₂) := ⟨by linarith, by linarith⟩
    obtain ⟨u, hu_Icc, hu_eq'⟩ :=
      intermediate_value_Icc (le_of_lt hu₁_lt_u₂) hcont_Icc hmem
    have hu_pos : 0 < u := lt_of_lt_of_le hu₁_pos hu_Icc.1
    have hu_eq : odds b u = A := by linarith
    let ℓ : ℝ → ℝ := fun x => -A * x + ∑ j, log (1 - exp (-b j * x))
    have hlik_eq : ∀ s > 0, likelihood a b s = exp (ℓ s⁻¹) := by
      intro s hs
      unfold likelihood
      have h1 : (∏ i, exp (-a i / s)) = exp (-A * s⁻¹) := by
        rw [← exp_sum]
        congr 1
        simp only [A, Finset.sum_mul, neg_mul, div_eq_mul_inv, Finset.sum_neg_distrib]
      have h2 : (∏ j, (1 - exp (-b j / s))) = exp (∑ j, log (1 - exp (-b j * s⁻¹))) := by
        rw [exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [div_eq_mul_inv, exp_log (hterm_pos' j (inv_pos.mpr hs))]
      rw [h1, h2, ← exp_add]
    have hℓ_deriv : ∀ x > 0, HasDerivAt ℓ (odds b x - A) x := by
      intro x hx
      have hlin : HasDerivAt (fun t => -A * t) (-A) x := by
        simpa using (hasDerivAt_id x).const_mul (-A)
      have hsum : HasDerivAt (fun t => ∑ j, log (1 - exp (-b j * t))) (odds b x) x := by
        unfold odds
        refine HasDerivAt.fun_sum fun j _ => ?_
        have h1 : HasDerivAt (fun t => -b j * t) (-b j) x := by
          simpa using (hasDerivAt_id x).const_mul (-b j)
        have h2 : HasDerivAt (fun t => 1 - exp (-b j * t)) (b j * exp (-b j * x)) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub h1.exp).congr_deriv (by ring)
        have h3 := h2.log (ne_of_gt (hterm_pos' j hx))
        refine h3.congr_deriv ?_
        have hden1 : exp (b j * x) - 1 ≠ 0 := ne_of_gt (hterm_pos j hx)
        have hden2 : 1 - exp (-b j * x) ≠ 0 := ne_of_gt (hterm_pos' j hx)
        rw [div_eq_div_iff hden2 hden1]
        have hexp : exp (-b j * x) * exp (b j * x) = 1 := by
          rw [← exp_add]
          simp
        calc b j * exp (-b j * x) * (exp (b j * x) - 1)
            = b j * (exp (-b j * x) * exp (b j * x) - exp (-b j * x)) := by ring
          _ = b j * (1 - exp (-b j * x)) := by rw [hexp]
      exact (hlin.add hsum).congr_deriv (by ring)
    have hℓ_max : ∀ v > 0, ℓ v ≤ ℓ u := by
      intro v hv
      rcases lt_trichotomy v u with hlt | rfl | hgt
      · have hcont : ContinuousOn ℓ (Set.Icc v u) :=
          fun x hx => (hℓ_deriv x (lt_of_lt_of_le hv hx.1)).continuousAt.continuousWithinAt
        have hderiv : ∀ x ∈ Set.Ioo v u, HasDerivAt ℓ (odds b x - A) x :=
          fun x hx => hℓ_deriv x (lt_trans hv hx.1)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ℓ (fun x => odds b x - A) hlt hcont hderiv
        have hc_pos : 0 < c := lt_trans hv hc.1
        have hodds_gt : A < odds b c := by
          rw [← hu_eq]
          exact hodds_anti hc_pos hu_pos hc.2
        have hpos : 0 < (ℓ u - ℓ v) / (u - v) := by linarith
        have hsub : 0 < ℓ u - ℓ v := (div_pos_iff_of_pos_right (by linarith)).mp hpos
        linarith
      · exact le_refl _
      · have hcont : ContinuousOn ℓ (Set.Icc u v) :=
          fun x hx => (hℓ_deriv x (lt_of_lt_of_le hu_pos hx.1)).continuousAt.continuousWithinAt
        have hderiv : ∀ x ∈ Set.Ioo u v, HasDerivAt ℓ (odds b x - A) x :=
          fun x hx => hℓ_deriv x (lt_trans hu_pos hx.1)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ℓ (fun x => odds b x - A) hgt hcont hderiv
        have hc_pos : 0 < c := lt_trans hu_pos hc.1
        have hodds_lt : odds b c < A := by
          rw [← hu_eq]
          exact hodds_anti hu_pos hc_pos hc.1
        have hneg : (ℓ v - ℓ u) / (v - u) < 0 := by linarith
        have hsub : ℓ v - ℓ u < 0 := by
          have := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hneg
          linarith
        linarith
    have hmax_u : Maximizes (likelihood a b) u⁻¹ := by
      refine ⟨inv_pos.mpr hu_pos, fun t ht => ?_⟩
      rw [hlik_eq t ht, hlik_eq u⁻¹ (inv_pos.mpr hu_pos), inv_inv]
      exact exp_le_exp.mpr (hℓ_max t⁻¹ (inv_pos.mpr ht))
    refine ⟨u, ⟨hu_pos, hu_eq, hmax_u⟩, ?_⟩
    rintro u' ⟨hu'_pos, hu'_eq, _⟩
    exact hodds_anti.injOn hu'_pos hu_pos (hu'_eq.trans hu_eq.symm)
  refine ⟨?_, hexist_unique⟩
  constructor
  · rintro ⟨s, hs_pos, hs_max⟩
    refine ⟨?_, ?_⟩
    · by_contra hm0
      have hm_eq : m = 0 := by omega
      have hk_pos : 0 < k := by omega
      have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      have hlt : likelihood a b s < likelihood a b (s / 2) := by
        unfold likelihood
        have hprod_m : ∀ t : ℝ, (∏ i : Fin m, exp (-a i / t)) = 1 := by
          intro t
          subst hm_eq
          simp
        rw [hprod_m s, hprod_m (s / 2), one_mul, one_mul]
        refine Finset.prod_lt_prod_of_nonempty ?_ ?_ hk_ne
        · intro j _
          have h1 : exp (-b j / s) < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (hb j)) hs_pos)
          linarith
        · intro j _
          have h1 : -b j / (s / 2) < -b j / s := by
            have : b j / s < b j / (s / 2) :=
              div_lt_div_of_pos_left (hb j) (by linarith) (by linarith)
            linarith [neg_div s (b j), neg_div (s / 2) (b j)]
          have h2 : exp (-b j / (s / 2)) < exp (-b j / s) := exp_lt_exp.mpr h1
          linarith
      linarith [hs_max (s / 2) (by linarith)]
    · by_contra hk0
      have hk_eq : k = 0 := by omega
      have hm_pos : 0 < m := by omega
      have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
      have hlt : likelihood a b s < likelihood a b (2 * s) := by
        unfold likelihood
        have hprod_k : ∀ t : ℝ, (∏ j : Fin k, (1 - exp (-b j / t))) = 1 := by
          intro t
          subst hk_eq
          simp
        rw [hprod_k s, hprod_k (2 * s), mul_one, mul_one]
        refine Finset.prod_lt_prod_of_nonempty ?_ ?_ hm_ne
        · intro i _
          exact exp_pos _
        · intro i _
          have h1 : -a i / s < -a i / (2 * s) := by
            have : a i / (2 * s) < a i / s :=
              div_lt_div_of_pos_left (ha i) hs_pos (by linarith)
            linarith [neg_div s (a i), neg_div (2 * s) (a i)]
          exact exp_lt_exp.mpr h1
      linarith [hs_max (2 * s) (by linarith)]
  · rintro ⟨hm, hk⟩
    obtain ⟨u, ⟨_, _, hmax⟩, _⟩ := hexist_unique hm hk
    exact ⟨u⁻¹, hmax⟩
