import OMAStatements.S_mo_450690
import Mathlib

open OMA.S_mo_450690 MeasureTheory

private lemma setIntegral_cube_one (g : ℝ → ℝ) :
    ∫ w in cube 1, g (w 0) = ∫ t in (0 : ℝ)..1, g t := by
  have hcube : cube 1 = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext w
    simp only [cube, Set.mem_Icc, Set.mem_preimage, MeasurableEquiv.funUnique_apply]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0 0, h1 0⟩
    · rintro ⟨h0, h1⟩
      exact ⟨fun i => by fin_cases i; exact h0, fun i => by fin_cases i; exact h1⟩
  rw [hcube]
  have hmp := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding g (Set.Icc (0 : ℝ) 1)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact hmp

private lemma entropy_le_log_card {α : Type} [Fintype α] [Nonempty α]
    (p : α → ℝ) (hp_pos : ∀ x, 0 < p x) (hp_sum : ∑ x, p x = 1) :
    -(∑ x, p x * Real.log (p x)) ≤ Real.log (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hle : ∑ x, p x * Real.log (1 / ((Fintype.card α : ℝ) * p x)) ≤
      ∑ x, p x * (1 / ((Fintype.card α : ℝ) * p x) - 1) := by
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left
    · exact Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hcard_pos (hp_pos x)))
    · exact (hp_pos x).le
  have hrhs : ∑ x, p x * (1 / ((Fintype.card α : ℝ) * p x) - 1) = 0 := by
    have hterm : ∀ x : α, p x * (1 / ((Fintype.card α : ℝ) * p x) - 1) =
        1 / (Fintype.card α : ℝ) - p x := by
      intro x
      have hx : p x ≠ 0 := (hp_pos x).ne'
      field_simp [hx]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp_sum]
    have hc : (Fintype.card α : ℝ) ≠ 0 := hcard_pos.ne'
    field_simp [hc]
    ring
  have hlhs : ∑ x, p x * Real.log (1 / ((Fintype.card α : ℝ) * p x)) =
      -Real.log (Fintype.card α : ℝ) - ∑ x, p x * Real.log (p x) := by
    have hterm : ∀ x : α, p x * Real.log (1 / ((Fintype.card α : ℝ) * p x)) =
        p x * (-Real.log (Fintype.card α : ℝ)) - p x * Real.log (p x) := by
      intro x
      rw [one_div, Real.log_inv, Real.log_mul hcard_pos.ne' (hp_pos x).ne']
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450690.main) := by
  intro hmain
  let K : ℕ := 1000000
  let M : ℝ := 60
  let S := Option (Fin K)
  let a : S → Fin 1 → ℝ := fun x _ => match x with | none => 0 | some _ => M
  have hJ_none : ∀ w : Fin 1 → ℝ, J a none w = 0 := by
    intro w; simp [J, a]
  have hJ_some : ∀ (i : Fin K) (w : Fin 1 → ℝ), J a (some i) w = M * w 0 := by
    intro i w; simp [J, a]
  have hJ_nonneg : ∀ x : S, ∀ w ∈ cube 1, 0 ≤ J a x w := by
    intro x w hw
    have hw0 : 0 ≤ w 0 := hw.1 0
    cases x with
    | none => rw [hJ_none]
    | some i => rw [hJ_some]; positivity
  have hineq : Ha a 1 ≤ Hq a 1 := hmain S 1 a hJ_nonneg 1 (by norm_num)
  have hZ : ∀ w : Fin 1 → ℝ, Z a 1 w = 1 + (K : ℝ) * Real.exp (-M * w 0) := by
    intro w
    unfold Z
    rw [Fintype.sum_option]
    simp [hJ_none, hJ_some]
  have hZ_pos : ∀ w : Fin 1 → ℝ, 0 < Z a 1 w := by
    intro w; rw [hZ w]; positivity
  set E : ℝ := ∫ v in cube 1, Z a 1 v with hE_def
  have hE_eq : E = 1 + (K : ℝ) * ((1 - Real.exp (-M)) / M) := by
    rw [hE_def]
    have h1 : ∫ v in cube 1, Z a 1 v =
        ∫ t in (0 : ℝ)..1, (1 + (K : ℝ) * Real.exp (-M * t)) := by
      simpa [hZ] using setIntegral_cube_one (fun t => 1 + (K : ℝ) * Real.exp (-M * t))
    rw [h1]
    have hint_exp : ∫ t in (0 : ℝ)..1, Real.exp (-M * t) = (1 - Real.exp (-M)) / M := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => -Real.exp (-M * s) / M) (Real.exp (-M * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => -M * s) (-M) t := by
          simpa using (hasDerivAt_id t).const_mul (-M)
        have h2 : HasDerivAt (fun s : ℝ => Real.exp (-M * s)) (Real.exp (-M * t) * (-M)) t :=
          h1.exp
        have h3 : HasDerivAt (fun s : ℝ => -Real.exp (-M * s) / M)
            (-(Real.exp (-M * t) * (-M)) / M) t := (h2.neg).div_const M
        convert h3 using 1
        have hM : M ≠ 0 := by norm_num [M]
        field_simp [hM]
      have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-M * t)) volume 0 1 :=
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-M * t)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp [M]
      ring
    rw [intervalIntegral.integral_add
      (continuous_const.intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ => (K : ℝ) * Real.exp (-M * t)).intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_exp]
    simp
  have hexp_M_le : Real.exp (-M) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp M := by
      have := Real.add_one_le_exp M
      linarith [show M = 60 from rfl]
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (by positivity) (by positivity)).mpr (by linarith)
  have hE_gt : (8000 : ℝ) < E := by
    rw [hE_eq]
    have hfrac : (1 : ℝ) / (2 * M) ≤ (1 - Real.exp (-M)) / M := by
      have hM : (0 : ℝ) < M := by norm_num [M]
      have hnum : (1 : ℝ) / 2 ≤ 1 - Real.exp (-M) := by linarith
      calc
        (1 : ℝ) / (2 * M) = (1 / 2) / M := by ring
        _ ≤ (1 - Real.exp (-M)) / M := div_le_div_of_nonneg_right hnum hM.le
    have hK : (0 : ℝ) ≤ (K : ℝ) := by positivity
    have hmul : (K : ℝ) * (1 / (2 * M)) ≤ (K : ℝ) * ((1 - Real.exp (-M)) / M) :=
      mul_le_mul_of_nonneg_left hfrac hK
    have hnum2 : (8000 : ℝ) < 1 + (K : ℝ) * (1 / (2 * M)) := by norm_num [K, M]
    linarith
  have hE_pos : 0 < E := by linarith
  have hHa_ge : Real.log E ≤ Ha a 1 := by
    unfold Ha
    have hfun : ∀ w ∈ cube 1,
        (Z a 1 w / E) * Real.log E ≤
          -(∑ x : S, (gibbs a 1 x w * nu a 1 w) * Real.log (gibbs a 1 x w * nu a 1 w)) := by
      intro w hw
      have hw0 : 0 ≤ w 0 := hw.1 0
      have hZw : Z a 1 w ≠ 0 := (hZ_pos w).ne'
      have hgn_none : gibbs a 1 none w * nu a 1 w = 1 / E := by
        unfold gibbs nu
        rw [hJ_none, ← hE_def]
        simp only [mul_zero, Real.exp_zero]
        field_simp [hZw, hE_pos.ne']
      have hgn_some : ∀ i : Fin K, gibbs a 1 (some i) w * nu a 1 w = Real.exp (-M * w 0) / E := by
        intro i
        unfold gibbs nu
        rw [hJ_some, ← hE_def]
        have : -1 * (M * w 0) = -M * w 0 := by ring
        rw [this]
        field_simp [hZw, hE_pos.ne']
      rw [Fintype.sum_option, hgn_none]
      simp_rw [hgn_some]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [one_div, Real.log_inv, Real.log_div (Real.exp_pos _).ne' hE_pos.ne', Real.log_exp]
      rw [hZ w]
      have hterm_nonneg : 0 ≤ (K : ℝ) * (Real.exp (-M * w 0) / E * (M * w 0)) := by positivity
      have halg : -(E⁻¹ * -Real.log E +
          (K : ℝ) * (Real.exp (-M * w 0) / E * (-M * w 0 - Real.log E))) =
          (1 + (K : ℝ) * Real.exp (-M * w 0)) / E * Real.log E +
          (K : ℝ) * (Real.exp (-M * w 0) / E * (M * w 0)) := by
        field_simp [hE_pos.ne']
        ring
      linarith
    have hcont_lhs : Continuous (fun w : Fin 1 → ℝ => (Z a 1 w / E) * Real.log E) := by
      have : (fun w : Fin 1 → ℝ => (Z a 1 w / E) * Real.log E) =
          (fun w => ((1 + (K : ℝ) * Real.exp (-M * w 0)) / E) * Real.log E) := by
        ext w; rw [hZ w]
      rw [this]
      fun_prop
    have hcont_rhs : Continuous (fun w : Fin 1 → ℝ =>
        -(∑ x : S, (gibbs a 1 x w * nu a 1 w) * Real.log (gibbs a 1 x w * nu a 1 w))) := by
      have hZ_cont : Continuous (fun w : Fin 1 → ℝ => Z a 1 w) := by
        have : (fun w : Fin 1 → ℝ => Z a 1 w) =
            (fun w => 1 + (K : ℝ) * Real.exp (-M * w 0)) := by ext w; exact hZ w
        rw [this]; fun_prop
      have hgn_cont : ∀ x : S, Continuous (fun w : Fin 1 → ℝ => gibbs a 1 x w * nu a 1 w) := by
        intro x
        unfold gibbs nu
        have hJ_cont : Continuous (fun w : Fin 1 → ℝ => J a x w) := by
          cases x with
          | none => simp only [hJ_none]; exact continuous_const
          | some i => simp only [hJ_some]; fun_prop
        exact ((Real.continuous_exp.comp (continuous_const.mul hJ_cont)).div
          hZ_cont (fun w => (hZ_pos w).ne')).mul (hZ_cont.div_const _)
      have hgn_pos : ∀ x : S, ∀ w : Fin 1 → ℝ, 0 < gibbs a 1 x w * nu a 1 w := by
        intro x w
        unfold gibbs nu
        rw [← hE_def]
        exact mul_pos (div_pos (Real.exp_pos _) (hZ_pos w)) (div_pos (hZ_pos w) hE_pos)
      apply Continuous.neg
      apply continuous_finsetSum
      intro x _
      exact (hgn_cont x).mul ((hgn_cont x).log (fun w => (hgn_pos x w).ne'))
    have hcompact : IsCompact (cube 1) := isCompact_Icc
    have hint_lhs : IntegrableOn (fun w : Fin 1 → ℝ => (Z a 1 w / E) * Real.log E)
        (cube 1) volume := hcont_lhs.continuousOn.integrableOn_compact hcompact
    have hint_rhs : IntegrableOn (fun w : Fin 1 → ℝ =>
        -(∑ x : S, (gibbs a 1 x w * nu a 1 w) * Real.log (gibbs a 1 x w * nu a 1 w)))
        (cube 1) volume := hcont_rhs.continuousOn.integrableOn_compact hcompact
    have hmono : ∫ w in cube 1, (Z a 1 w / E) * Real.log E ≤
        ∫ w in cube 1, -(∑ x : S, (gibbs a 1 x w * nu a 1 w) *
          Real.log (gibbs a 1 x w * nu a 1 w)) :=
      setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc hfun
    rw [integral_neg] at hmono
    have hval : ∫ w in cube 1, (Z a 1 w / E) * Real.log E = Real.log E := by
      have : (fun w : Fin 1 → ℝ => (Z a 1 w / E) * Real.log E) =
          (fun w => (Real.log E / E) * Z a 1 w) := by ext w; ring
      rw [this, integral_const_mul, ← hE_def]
      field_simp [hE_pos.ne']
    linarith
  have hHq_le : Hq a 1 ≤ (1 / 2 : ℝ) * Real.log ((K : ℝ) + 1) + 1 / 2 := by
    let hfun : ℝ → ℝ := fun t =>
      -(∑ x : S, gibbs a 1 x (fun _ => t) * Real.log (gibbs a 1 x (fun _ => t)))
    have hHq_eq : Hq a 1 = ∫ t in (0 : ℝ)..1, hfun t := by
      unfold Hq
      rw [← integral_neg]
      have harg : (fun w : Fin 1 → ℝ =>
          -(∑ x : S, gibbs a 1 x w * Real.log (gibbs a 1 x w))) =
          (fun w => hfun (w 0)) := by
        ext w
        have hw : w = (fun _ : Fin 1 => w 0) := by
          ext i; fin_cases i; rfl
        conv_lhs => rw [hw]
      rw [harg]
      exact setIntegral_cube_one hfun
    rw [hHq_eq]
    have hfun_formula : ∀ t : ℝ,
        hfun t = Real.log (1 + (K : ℝ) * Real.exp (-M * t)) +
          ((K : ℝ) * Real.exp (-M * t) / (1 + (K : ℝ) * Real.exp (-M * t))) * (M * t) := by
      intro t
      dsimp only [hfun]
      rw [Fintype.sum_option]
      have hZt : Z a 1 (fun _ => t) = 1 + (K : ℝ) * Real.exp (-M * t) := hZ (fun _ => t)
      have hZt_pos : 0 < 1 + (K : ℝ) * Real.exp (-M * t) := by positivity
      have hg_none : gibbs a 1 none (fun _ => t) = 1 / (1 + (K : ℝ) * Real.exp (-M * t)) := by
        unfold gibbs
        rw [hJ_none, hZt]
        simp
      have hg_some : ∀ i : Fin K, gibbs a 1 (some i) (fun _ => t) =
          Real.exp (-M * t) / (1 + (K : ℝ) * Real.exp (-M * t)) := by
        intro i
        unfold gibbs
        rw [hJ_some, hZt]
        have : -1 * (M * t) = -M * t := by ring
        rw [this]
      rw [hg_none]
      simp_rw [hg_some]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [one_div, Real.log_inv, Real.log_div (Real.exp_pos _).ne' hZt_pos.ne', Real.log_exp]
      field_simp [hZt_pos.ne']
      ring
    have hfun_cont : Continuous hfun := by
      have : hfun = fun t => Real.log (1 + (K : ℝ) * Real.exp (-M * t)) +
          ((K : ℝ) * Real.exp (-M * t) / (1 + (K : ℝ) * Real.exp (-M * t))) * (M * t) :=
        funext hfun_formula
      rw [this]
      refine Continuous.add ?_ ?_
      · exact (by fun_prop : Continuous fun t : ℝ => 1 + (K : ℝ) * Real.exp (-M * t)).log
          (fun t => by positivity)
      · exact ((by fun_prop : Continuous fun t : ℝ => (K : ℝ) * Real.exp (-M * t)).div
          (by fun_prop : Continuous fun t : ℝ => 1 + (K : ℝ) * Real.exp (-M * t))
          (fun t => by positivity)).mul (by fun_prop)
    have hsplit : ∫ t in (0 : ℝ)..1, hfun t =
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), hfun t) + (∫ t in (1 / 2 : ℝ)..1, hfun t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hfun_cont.intervalIntegrable 0 (1 / 2)) (hfun_cont.intervalIntegrable (1 / 2) 1)]
    rw [hsplit]
    have hpart1 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), hfun t ≤
        (1 / 2 : ℝ) * Real.log ((K : ℝ) + 1) := by
      have hbound1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), hfun t ≤ Real.log ((K : ℝ) + 1) := by
        intro t _
        have hcard : (Fintype.card S : ℝ) = (K : ℝ) + 1 := by
          simp [S, add_comm]
        rw [← hcard]
        apply entropy_le_log_card (fun x => gibbs a 1 x (fun _ => t))
        · intro x
          unfold gibbs
          exact div_pos (Real.exp_pos _) (hZ_pos _)
        · unfold gibbs
          rw [← Finset.sum_div]
          exact div_self (hZ_pos _).ne'
      have hle := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (hfun_cont.intervalIntegrable 0 (1 / 2)) (continuous_const.intervalIntegrable 0 (1 / 2))
        hbound1
      simpa using hle
    have hpart2 : ∫ t in (1 / 2 : ℝ)..1, hfun t ≤ 1 / 2 := by
      have hbound2 : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, hfun t ≤ 1 := by
        intro t ht
        rw [hfun_formula t]
        set u : ℝ := (K : ℝ) * Real.exp (-M * t)
        have hu_pos : 0 < u := by positivity
        have hlog_le : Real.log (1 + u) ≤ u := by
          have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u)
          linarith
        have hfrac_le : u / (1 + u) ≤ u := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        have hMt_le : M * t ≤ M := by
          have hM : (0 : ℝ) ≤ M := by norm_num [M]
          nlinarith [ht.2]
        have hsum_le : Real.log (1 + u) + u / (1 + u) * (M * t) ≤ u * (1 + M) := by
          have h1 : u / (1 + u) * (M * t) ≤ u * M := by
            have hMt0 : 0 ≤ M * t := by
              have hM : (0 : ℝ) ≤ M := by norm_num [M]
              nlinarith [ht.1]
            exact mul_le_mul hfrac_le hMt_le hMt0 hu_pos.le
          linarith
        have hexp_le : Real.exp (-M * t) ≤ Real.exp (-30) := by
          apply Real.exp_le_exp.mpr
          have : -M * t ≤ -30 := by
            have hM : M = 60 := rfl
            linarith [ht.1]
          exact this
        have hpow : (2 : ℝ) ^ (30 : ℕ) ≤ Real.exp 30 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ)
            linarith
          calc
            (2 : ℝ) ^ (30 : ℕ) ≤ (Real.exp 1) ^ (30 : ℕ) :=
              pow_le_pow_left₀ (by norm_num) h2 30
            _ = Real.exp 30 := by
              rw [← Real.exp_nat_mul]
              norm_num
        have hexp30 : Real.exp (-30) ≤ 1 / (2 : ℝ) ^ (30 : ℕ) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by positivity) hpow
        have hu_le : u ≤ (K : ℝ) * (1 / (2 : ℝ) ^ (30 : ℕ)) :=
          mul_le_mul_of_nonneg_left (hexp_le.trans hexp30) (by positivity)
        have hnum : (K : ℝ) * (1 / (2 : ℝ) ^ (30 : ℕ)) * (1 + M) ≤ 1 := by norm_num [K, M]
        have hM1 : 0 ≤ 1 + M := by norm_num [M]
        nlinarith
      have hle := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (hfun_cont.intervalIntegrable (1 / 2) 1) (continuous_const.intervalIntegrable (1 / 2) 1)
        hbound2
      rw [intervalIntegral.integral_const] at hle
      norm_num at hle
      exact hle
    linarith
  have hlog_strict : (1 / 2 : ℝ) * Real.log ((K : ℝ) + 1) + 1 / 2 < Real.log E := by
    have hlogE : Real.log 8000 < Real.log E := Real.log_lt_log (by norm_num) hE_gt
    have hexp1 : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have hmul : ((K : ℝ) + 1) * Real.exp 1 < (8000 : ℝ) * 8000 := by
      have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have h1 : ((K : ℝ) + 1) * Real.exp 1 < ((K : ℝ) + 1) * 3 :=
        mul_lt_mul_of_pos_left hexp1 hK1
      have h2 : ((K : ℝ) + 1) * 3 < (8000 : ℝ) * 8000 := by norm_num [K]
      linarith
    have hlog_lt : Real.log (((K : ℝ) + 1) * Real.exp 1) < Real.log ((8000 : ℝ) * 8000) :=
      Real.log_lt_log (by positivity) hmul
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_mul (by norm_num) (by norm_num)] at hlog_lt
    have h2 : Real.log ((K : ℝ) + 1) + 1 < 2 * Real.log (8000 : ℝ) := by
      have : Real.log (8000 : ℝ) + Real.log (8000 : ℝ) = 2 * Real.log (8000 : ℝ) := by ring
      linarith
    have hhalf : (1 / 2 : ℝ) * Real.log ((K : ℝ) + 1) + 1 / 2 < Real.log (8000 : ℝ) := by
      have : (1 / 2 : ℝ) * (Real.log ((K : ℝ) + 1) + 1) < (1 / 2 : ℝ) * (2 * Real.log (8000 : ℝ)) :=
        mul_lt_mul_of_pos_left h2 (by norm_num)
      linarith
    exact lt_trans hhalf hlogE
  linarith
