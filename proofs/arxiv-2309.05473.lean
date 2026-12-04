import OMAStatements.S_arxiv_2309_05473

open Real Filter Topology OMA.S_arxiv_2309_05473

private noncomputable def stirlingErr (n : ℕ) : ℝ :=
  log (n.factorial : ℝ) -
    ((n : ℝ) * log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * log (n : ℝ) + (1 / 2 : ℝ) * log (2 * π))

private lemma stirlingErr_eq (n : ℕ) (hn : 1 ≤ n) :
    stirlingErr n = log (Stirling.stirlingSeq n) - log (√π) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hsqrt_pos : (0 : ℝ) < √(2 * (n : ℝ)) := Real.sqrt_pos.mpr h2n_pos
  have hexp_pos : (0 : ℝ) < exp 1 := exp_pos 1
  have hdiv_pos : (0 : ℝ) < (n : ℝ) / exp 1 := div_pos hn_pos hexp_pos
  have hpow_pos : (0 : ℝ) < ((n : ℝ) / exp 1) ^ n := pow_pos hdiv_pos n
  have hseq_def : Stirling.stirlingSeq n =
      (n.factorial : ℝ) / (√(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n) := rfl
  have hlog_seq :
      log (Stirling.stirlingSeq n) =
        log (n.factorial : ℝ) - (log (√(2 * (n : ℝ))) + log (((n : ℝ) / exp 1) ^ n)) := by
    rw [hseq_def, log_div hfac_pos.ne' (mul_pos hsqrt_pos hpow_pos).ne',
      log_mul hsqrt_pos.ne' hpow_pos.ne']
  have hlog_sqrt : log (√(2 * (n : ℝ))) = (1 / 2 : ℝ) * log 2 + (1 / 2 : ℝ) * log (n : ℝ) := by
    rw [log_sqrt h2n_pos.le, log_mul (by norm_num) hn_pos.ne']
    ring
  have hlog_pow : log (((n : ℝ) / exp 1) ^ n) = (n : ℝ) * log (n : ℝ) - (n : ℝ) := by
    rw [log_pow, log_div hn_pos.ne' hexp_pos.ne', log_exp]
    ring
  have hlog_sqrt_pi : log (√π) = (1 / 2 : ℝ) * log π := by
    rw [log_sqrt pi_pos.le]
    ring
  have hlog_2pi : log (2 * π) = log 2 + log π :=
    log_mul (by norm_num) pi_pos.ne'
  dsimp only [stirlingErr]
  rw [hlog_seq, hlog_sqrt, hlog_pow, hlog_sqrt_pi, hlog_2pi]
  ring

private lemma tendsto_stirlingErr : Tendsto stirlingErr atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => log (Stirling.stirlingSeq n) - log (√π)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => log (Stirling.stirlingSeq n)) atTop (𝓝 (log (√π))) :=
      (continuousAt_log (Real.sqrt_pos.mpr pi_pos).ne').tendsto.comp
        Stirling.tendsto_stirlingSeq_sqrt_pi
    simpa using h1.sub (tendsto_const_nhds (x := log (√π)))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (stirlingErr_eq n hn).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_05473.main := by
  intro N w hN hw
  refine ⟨?_, ?_⟩
  · intro d hd
    dsimp only [c]
    rw [if_neg hd]
  · set aNat : ℕ := ∑ i : Fin N, w i
    have haNat_pos : 0 < aNat := by
      let i0 : Fin N := ⟨0, hN⟩
      exact lt_of_lt_of_le (hw i0) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0))
    have ha_eq : (aNat : ℝ) = ∑ i : Fin N, (w i : ℝ) := by
      dsimp only [aNat]
      push_cast
      rfl
    have ha_pos : (0 : ℝ) < (aNat : ℝ) := by exact_mod_cast haNat_pos
    have hdiff_eq : ∀ k : ℕ, 1 ≤ k →
        log (c w (k * aNat)) - rhs w k =
          stirlingErr (k * aNat) - ∑ i : Fin N, stirlingErr (w i * k) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hc_eq : c w (k * aNat) =
          ((k * aNat).factorial : ℝ) / ∏ i : Fin N, ((w i * k).factorial : ℝ) := by
        dsimp only [c]
        have hdvd : (∑ i : Fin N, w i) ∣ k * aNat := dvd_mul_left aNat k
        rw [if_pos hdvd]
        have hdiv : k * aNat / (∑ j : Fin N, w j) = k := Nat.mul_div_cancel k haNat_pos
        simp only [hdiv]
      have hnum_pos : (0 : ℝ) < ((k * aNat).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (k * aNat)
      have hden_pos : (0 : ℝ) < ∏ i : Fin N, ((w i * k).factorial : ℝ) :=
        Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (w i * k)
      have hlog_c : log (c w (k * aNat)) =
          log ((k * aNat).factorial : ℝ) - ∑ i : Fin N, log ((w i * k).factorial : ℝ) := by
        rw [hc_eq, log_div hnum_pos.ne' hden_pos.ne',
          log_prod fun i _ => (by exact_mod_cast Nat.factorial_ne_zero (w i * k) : ((w i * k).factorial : ℝ) ≠ 0)]
      have hfac_ka : log ((k * aNat).factorial : ℝ) =
          stirlingErr (k * aNat) +
            ((k : ℝ) * (aNat : ℝ) * log ((k : ℝ) * (aNat : ℝ)) - (k : ℝ) * (aNat : ℝ) +
              (1 / 2 : ℝ) * log ((k : ℝ) * (aNat : ℝ)) + (1 / 2 : ℝ) * log (2 * π)) := by
        dsimp only [stirlingErr]
        push_cast
        ring
      have hfac_wi : ∀ i : Fin N, log ((w i * k).factorial : ℝ) =
          stirlingErr (w i * k) +
            ((w i : ℝ) * (k : ℝ) * (log (w i : ℝ) + log (k : ℝ)) - (w i : ℝ) * (k : ℝ) +
              (1 / 2 : ℝ) * (log (w i : ℝ) + log (k : ℝ)) + (1 / 2 : ℝ) * log (2 * π)) := by
        intro i
        have hwi_pos : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
        dsimp only [stirlingErr]
        push_cast
        rw [log_mul hwi_pos.ne' hk_pos.ne']
        ring
      have hsum_wi :
          (∑ i : Fin N, log ((w i * k).factorial : ℝ)) =
            (∑ i : Fin N, stirlingErr (w i * k)) +
              (k : ℝ) * (∑ i : Fin N, (w i : ℝ) * log (w i : ℝ)) +
              (k : ℝ) * (aNat : ℝ) * log (k : ℝ) -
              (k : ℝ) * (aNat : ℝ) +
              (1 / 2 : ℝ) * (∑ i : Fin N, log (w i : ℝ)) +
              (N : ℝ) * ((1 / 2 : ℝ) * log (k : ℝ)) +
              (N : ℝ) * ((1 / 2 : ℝ) * log (2 * π)) := by
        calc
          (∑ i : Fin N, log ((w i * k).factorial : ℝ))
              = ∑ i : Fin N, (stirlingErr (w i * k) +
                  ((w i : ℝ) * (k : ℝ) * (log (w i : ℝ) + log (k : ℝ)) - (w i : ℝ) * (k : ℝ) +
                    (1 / 2 : ℝ) * (log (w i : ℝ) + log (k : ℝ)) + (1 / 2 : ℝ) * log (2 * π))) :=
            Finset.sum_congr rfl fun i _ => hfac_wi i
          _ = (∑ i : Fin N, stirlingErr (w i * k)) +
                (∑ i : Fin N, (k : ℝ) * ((w i : ℝ) * log (w i : ℝ))) +
                (∑ i : Fin N, (w i : ℝ) * ((k : ℝ) * log (k : ℝ))) -
                (∑ i : Fin N, (w i : ℝ) * (k : ℝ)) +
                (∑ i : Fin N, (1 / 2 : ℝ) * log (w i : ℝ)) +
                (∑ _i : Fin N, (1 / 2 : ℝ) * log (k : ℝ)) +
                (∑ _i : Fin N, (1 / 2 : ℝ) * log (2 * π)) := by
            simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          _ = (∑ i : Fin N, stirlingErr (w i * k)) +
                (k : ℝ) * (∑ i : Fin N, (w i : ℝ) * log (w i : ℝ)) +
                (k : ℝ) * (aNat : ℝ) * log (k : ℝ) -
                (k : ℝ) * (aNat : ℝ) +
                (1 / 2 : ℝ) * (∑ i : Fin N, log (w i : ℝ)) +
                (N : ℝ) * ((1 / 2 : ℝ) * log (k : ℝ)) +
                (N : ℝ) * ((1 / 2 : ℝ) * log (2 * π)) := by
            rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
              Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, nsmul_eq_mul, ← ha_eq]
            ring
      have hlog_ka : log ((k : ℝ) * (aNat : ℝ)) = log (k : ℝ) + log (aNat : ℝ) :=
        log_mul hk_pos.ne' ha_pos.ne'
      rw [hlog_c, hfac_ka, hsum_wi]
      dsimp only [rhs]
      rw [← ha_eq, hlog_ka]
      field_simp [ha_pos.ne']
      ring
    have hlim_ka : Tendsto (fun k : ℕ => stirlingErr (k * aNat)) atTop (𝓝 0) :=
      tendsto_stirlingErr.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by
        calc
          b ≤ k := hk
          _ = k * 1 := (mul_one k).symm
          _ ≤ k * aNat := Nat.mul_le_mul_left k haNat_pos⟩)
    have hlim_sum : Tendsto (fun k : ℕ => ∑ i : Fin N, stirlingErr (w i * k)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _i : Fin N, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finset_sum Finset.univ fun i _ => ?_
      exact tendsto_stirlingErr.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by
        calc
          b ≤ k := hk
          _ = 1 * k := (one_mul k).symm
          _ ≤ w i * k := Nat.mul_le_mul_right k (hw i)⟩)
    have hlim_diff : Tendsto (fun k : ℕ => stirlingErr (k * aNat) - ∑ i : Fin N, stirlingErr (w i * k))
        atTop (𝓝 0) := by
      simpa using hlim_ka.sub hlim_sum
    refine hlim_diff.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact (hdiff_eq k hk).symm
