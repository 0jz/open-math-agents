import OMAStatements.S_mo_364731

open MeasureTheory Filter Topology OMA.S_mo_364731

private lemma pow_mul_exp_neg_le {s : ℝ} (hs : 0 < s) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ k * Real.exp (-s * t) ≤ ((k.factorial : ℝ) / (s / 2) ^ k) * Real.exp (-(s / 2) * t) := by
  have hr : 0 < s / 2 := by linarith
  have hrt : 0 ≤ (s / 2) * t := by positivity
  have hexp : ((s / 2) * t) ^ k / (k.factorial : ℝ) ≤ Real.exp ((s / 2) * t) := by
    have hsum := Real.sum_le_exp_of_nonneg hrt (k + 1)
    have hsingle : ((s / 2) * t) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), ((s / 2) * t) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => ((s / 2) * t) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact hsingle.trans hsum
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hrk_pos : (0 : ℝ) < (s / 2) ^ k := by positivity
  have htk : t ^ k ≤ ((k.factorial : ℝ) / (s / 2) ^ k) * Real.exp ((s / 2) * t) := by
    rw [mul_pow] at hexp
    have h1 : (s / 2) ^ k * t ^ k ≤ Real.exp ((s / 2) * t) * (k.factorial : ℝ) :=
      (div_le_iff₀ hfac_pos).mp hexp
    rw [div_mul_eq_mul_div, le_div_iff₀ hrk_pos]
    linarith
  calc t ^ k * Real.exp (-s * t)
      ≤ (((k.factorial : ℝ) / (s / 2) ^ k) * Real.exp ((s / 2) * t)) * Real.exp (-s * t) :=
        mul_le_mul_of_nonneg_right htk (le_of_lt (Real.exp_pos _))
    _ = ((k.factorial : ℝ) / (s / 2) ^ k) * Real.exp (-(s / 2) * t) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

private lemma integrableOn_pow_mul_exp_neg {s : ℝ} (hs : 0 < s) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-s * t)) (Set.Ioi 0) volume := by
  have hdom : IntegrableOn (fun t : ℝ => ((k.factorial : ℝ) / (s / 2) ^ k) * Real.exp (-(s / 2) * t))
      (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -(s / 2) < 0) 0).const_mul _
  have hcont : Continuous (fun t : ℝ => t ^ k * Real.exp (-s * t)) :=
    (continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_mul_exp_neg_le hs k ht0

private lemma tendsto_pow_mul_exp_neg_zero {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-s * t)) atTop (nhds 0) := by
  have hupper : Tendsto (fun t : ℝ => ((k.factorial : ℝ) / (s / 2) ^ k) * Real.exp (-(s / 2) * t))
      atTop (nhds 0) := by
    have hlin : Tendsto (fun t : ℝ => -(s / 2) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith : -(s / 2) < 0) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul ((k.factorial : ℝ) / (s / 2) ^ k)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    positivity
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact pow_mul_exp_neg_le hs k ht

private lemma integral_Ioi_pow_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    ∀ k : ℕ, ∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-s * t) = (k.factorial : ℝ) / s ^ (k + 1)
  | 0 => by
    let F : ℝ → ℝ := fun t => -Real.exp (-s * t) / s
    have hcont : ContinuousWithinAt F (Set.Ici 0) 0 :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.div_const s).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (Real.exp (-s * t)) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ => -s * x) (-s) t := by
        simpa using (hasDerivAt_id t).const_mul (-s)
      have h1 : HasDerivAt F (-(-s * Real.exp (-s * t)) / s) t :=
        ((hlin.exp.congr_deriv (by ring)).neg).div_const s
      refine h1.congr_deriv ?_
      field_simp [hs.ne']
    have htend : Tendsto F atTop (nhds 0) := by
      have h := tendsto_pow_mul_exp_neg_zero hs 0
      simpa [F, pow_zero, one_mul] using (h.neg).div_const s
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
      (integrableOn_exp_mul_Ioi (by linarith : -s < 0) 0) htend
    simpa [F, pow_zero, one_mul, Nat.factorial_zero, neg_div, neg_neg, one_div] using hint
  | k + 1 => by
    have ih := integral_Ioi_pow_mul_exp_neg hs k
    let F : ℝ → ℝ := fun t => -(t ^ (k + 1) * Real.exp (-s * t)) / s
    have hcont : ContinuousWithinAt F (Set.Ici 0) 0 :=
      (((continuous_pow (k + 1)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).neg.div_const s).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasDerivAt F (t ^ (k + 1) * Real.exp (-s * t) -
          ((k + 1 : ℝ) / s) * (t ^ k * Real.exp (-s * t))) t := by
      intro t _
      have hp : HasDerivAt (fun x : ℝ => x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t :=
        hasDerivAt_pow (k + 1) t
      have he : HasDerivAt (fun x : ℝ => Real.exp (-s * x)) (-s * Real.exp (-s * t)) t := by
        have hlin : HasDerivAt (fun x : ℝ => -s * x) (-s) t := by
          simpa using (hasDerivAt_id t).const_mul (-s)
        exact hlin.exp.congr_deriv (by ring)
      have hprod := hp.mul he
      have hF := (hprod.neg).div_const s
      refine hF.congr_deriv ?_
      push_cast
      field_simp [hs.ne']
      ring
    have hint1 := integrableOn_pow_mul_exp_neg hs (k + 1)
    have hint2 := (integrableOn_pow_mul_exp_neg hs k).const_mul ((k + 1 : ℝ) / s)
    have htend : Tendsto F atTop (nhds 0) := by
      simpa [F] using ((tendsto_pow_mul_exp_neg_zero hs (k + 1)).neg).div_const s
    have hzero := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hint1.sub hint2) htend
    rw [integral_sub hint1 hint2, integral_const_mul] at hzero
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero, sub_eq_zero, ih] at hzero
    rw [hzero, Nat.factorial_succ]
    push_cast
    field_simp [hs.ne']
    ring

private lemma psd_L_pow {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (c : Fin n → ℝ) (m : ℕ)
    (hm : 1 ≤ m) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * (a i * a j / (a i + a j) ^ 2) ^ m := by
  have h2m : 2 * m = (2 * m - 1) + 1 := by omega
  have hfac_pos : (0 : ℝ) < ((2 * m - 1).factorial : ℝ) := by positivity
  have hterm : ∀ i j : Fin n,
      c i * c j * (a i * a j / (a i + a j) ^ 2) ^ m =
        (1 / ((2 * m - 1).factorial : ℝ)) *
          ∫ t in Set.Ioi (0 : ℝ),
            t ^ (2 * m - 1) * (c i * a i ^ m * Real.exp (-a i * t)) *
              (c j * a j ^ m * Real.exp (-a j * t)) := by
    intro i j
    have hs : 0 < a i + a j := add_pos (ha i) (ha j)
    have hint := integral_Ioi_pow_mul_exp_neg hs (2 * m - 1)
    have hfn : (fun t : ℝ => t ^ (2 * m - 1) * (c i * a i ^ m * Real.exp (-a i * t)) *
        (c j * a j ^ m * Real.exp (-a j * t))) =
        fun t : ℝ => (c i * c j * a i ^ m * a j ^ m) * (t ^ (2 * m - 1) * Real.exp (-(a i + a j) * t)) := by
      ext t
      have hexp : Real.exp (-a i * t) * Real.exp (-a j * t) = Real.exp (-(a i + a j) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc t ^ (2 * m - 1) * (c i * a i ^ m * Real.exp (-a i * t)) * (c j * a j ^ m * Real.exp (-a j * t))
          = (c i * c j * a i ^ m * a j ^ m) * (t ^ (2 * m - 1) * (Real.exp (-a i * t) * Real.exp (-a j * t))) := by ring
        _ = _ := by rw [hexp]
    rw [hfn, integral_const_mul, hint, ← h2m]
    rw [div_pow, mul_pow, ← pow_mul]
    field_simp [hfac_pos.ne']
  have hint_ij : ∀ i j : Fin n,
      IntegrableOn (fun t : ℝ => t ^ (2 * m - 1) * (c i * a i ^ m * Real.exp (-a i * t)) *
        (c j * a j ^ m * Real.exp (-a j * t))) (Set.Ioi 0) volume := by
    intro i j
    have hfn : (fun t : ℝ => t ^ (2 * m - 1) * (c i * a i ^ m * Real.exp (-a i * t)) *
        (c j * a j ^ m * Real.exp (-a j * t))) =
        fun t : ℝ => (c i * c j * a i ^ m * a j ^ m) * (t ^ (2 * m - 1) * Real.exp (-(a i + a j) * t)) := by
      ext t
      have hexp : Real.exp (-a i * t) * Real.exp (-a j * t) = Real.exp (-(a i + a j) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc t ^ (2 * m - 1) * (c i * a i ^ m * Real.exp (-a i * t)) * (c j * a j ^ m * Real.exp (-a j * t))
          = (c i * c j * a i ^ m * a j ^ m) * (t ^ (2 * m - 1) * (Real.exp (-a i * t) * Real.exp (-a j * t))) := by ring
        _ = _ := by rw [hexp]
    rw [hfn]
    exact (integrableOn_pow_mul_exp_neg (add_pos (ha i) (ha j)) (2 * m - 1)).const_mul _
  simp_rw [hterm, ← Finset.mul_sum]
  refine mul_nonneg (by positivity) ?_
  have hsum_int : ∀ i : Fin n,
      ∑ j : Fin n, ∫ t in Set.Ioi (0 : ℝ),
        t ^ (2 * m - 1) * (c i * a i ^ m * Real.exp (-a i * t)) *
          (c j * a j ^ m * Real.exp (-a j * t)) =
      ∫ t in Set.Ioi (0 : ℝ), ∑ j : Fin n,
        t ^ (2 * m - 1) * (c i * a i ^ m * Real.exp (-a i * t)) *
          (c j * a j ^ m * Real.exp (-a j * t)) := fun i =>
    (integral_finsetSum Finset.univ fun j _ => hint_ij i j).symm
  simp_rw [hsum_int]
  rw [← integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => hint_ij i j]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have hsq : ∑ i : Fin n, ∑ j : Fin n,
      t ^ (2 * m - 1) * (c i * a i ^ m * Real.exp (-a i * t)) *
        (c j * a j ^ m * Real.exp (-a j * t)) =
      t ^ (2 * m - 1) * (∑ i : Fin n, c i * a i ^ m * Real.exp (-a i * t)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, mul_assoc]
  rw [hsq]
  have ht0 : 0 ≤ t := le_of_lt ht
  positivity

private lemma partial_sum_cube (x : ℝ) :
    ∀ N : ℕ, (1 - x) ^ 3 * (∑ k ∈ Finset.range N, ((k + 1 : ℝ) * (k + 2) / 2) * x ^ k) =
      1 - ((N + 1 : ℝ) * (N + 2) / 2) * x ^ N +
        (N : ℝ) * (N + 2) * x ^ (N + 1) - ((N : ℝ) * (N + 1) / 2) * x ^ (N + 2)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, partial_sum_cube x N]
    push_cast
    ring

private lemma nat_sq_le_nine_mul_two_pow : ∀ N : ℕ, (N + 2 : ℝ) ^ 2 ≤ 9 * (2 : ℝ) ^ N
  | 0 => by norm_num
  | 1 => by norm_num
  | N + 2 => by
    have ih := nat_sq_le_nine_mul_two_pow (N + 1)
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [pow_succ (2 : ℝ)]
    push_cast at ih ⊢
    nlinarith

private lemma tendsto_partial_sum {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ((k + 1 : ℝ) * (k + 2) / 2) * x ^ (k + 2))
      atTop (nhds (x ^ 2 / (1 - x) ^ 3)) := by
  have h1x : 1 - x ≠ 0 := by linarith
  have hpow0 : Tendsto (fun N : ℕ => (N + 2 : ℝ) ^ 2 * x ^ N) atTop (nhds 0) := by
    have hhalf : Tendsto (fun N : ℕ => 9 * ((1 / 2 : ℝ) ^ N)) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 9
    refine squeeze_zero (fun N => by positivity) (fun N => ?_) hhalf
    calc (N + 2 : ℝ) ^ 2 * x ^ N
        ≤ (9 * (2 : ℝ) ^ N) * (1 / 4 : ℝ) ^ N :=
          mul_le_mul (nat_sq_le_nine_mul_two_pow N) (pow_le_pow_left₀ hx0 hx4 N) (by positivity) (by positivity)
      _ = 9 * ((2 : ℝ) * (1 / 4)) ^ N := by rw [mul_assoc, ← mul_pow]
      _ = 9 * (1 / 2 : ℝ) ^ N := by norm_num
  have hrem : Tendsto (fun N : ℕ =>
      1 - ((N + 1 : ℝ) * (N + 2) / 2) * x ^ N +
        (N : ℝ) * (N + 2) * x ^ (N + 1) - ((N : ℝ) * (N + 1) / 2) * x ^ (N + 2))
      atTop (nhds 1) := by
    have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℝ) * (N + 2) / 2) * x ^ N) atTop (nhds 0) :=
      squeeze_zero (fun N => by positivity) (fun N => by
        have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        nlinarith [pow_nonneg hx0 N]) hpow0
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) * (N + 2) * x ^ (N + 1)) atTop (nhds 0) :=
      squeeze_zero (fun N => by positivity) (fun N => by
        have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hxN : 0 ≤ x ^ N := pow_nonneg hx0 N
        have hxp : x ^ (N + 1) ≤ x ^ N := by rw [pow_succ]; nlinarith
        have hc : (N : ℝ) * (N + 2) ≤ (N + 2 : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul hc hxp (pow_nonneg hx0 _) (by positivity)) hpow0
    have h3 : Tendsto (fun N : ℕ => ((N : ℝ) * (N + 1) / 2) * x ^ (N + 2)) atTop (nhds 0) :=
      squeeze_zero (fun N => by positivity) (fun N => by
        have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hxN : 0 ≤ x ^ N := pow_nonneg hx0 N
        have hxp : x ^ (N + 2) ≤ x ^ N := pow_le_pow_of_le_one hx0 (by linarith) (by omega)
        have hc : (N : ℝ) * (N + 1) / 2 ≤ (N + 2 : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul hc hxp (pow_nonneg hx0 _) (by positivity)) hpow0
    simpa using ((tendsto_const_nhds.sub h1).add h2).sub h3
  have heq : (fun N : ℕ => ∑ k ∈ Finset.range N, ((k + 1 : ℝ) * (k + 2) / 2) * x ^ (k + 2)) =
      fun N : ℕ => (x ^ 2 / (1 - x) ^ 3) *
        (1 - ((N + 1 : ℝ) * (N + 2) / 2) * x ^ N +
          (N : ℝ) * (N + 2) * x ^ (N + 1) - ((N : ℝ) * (N + 1) / 2) * x ^ (N + 2)) := by
    ext N
    rw [← partial_sum_cube x N]
    have hpull : ∑ k ∈ Finset.range N, ((k + 1 : ℝ) * (k + 2) / 2) * x ^ (k + 2) =
        x ^ 2 * ∑ k ∈ Finset.range N, ((k + 1 : ℝ) * (k + 2) / 2) * x ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add]; ring
    rw [hpull]
    field_simp [h1x]
  rw [heq]
  simpa using hrem.const_mul (x ^ 2 / (1 - x) ^ 3)

theorem OMA.solution : type_of% @OMA.S_mo_364731.main := by
  intro n a c ha
  let aR : Fin n → ℝ := fun i => (a i : ℝ)
  have haR : ∀ i, 0 < aR i := fun i => Rat.cast_pos.mpr (ha i)
  let L : Fin n → Fin n → ℝ := fun i j => aR i * aR j / (aR i + aR j) ^ 2
  have hL_pos : ∀ i j, 0 ≤ L i j := fun i j => by
    dsimp [L]; have := haR i; have := haR j; positivity
  have hL_le : ∀ i j, L i j ≤ 1 / 4 := fun i j => by
    dsimp [L]
    have hden : 0 < (aR i + aR j) ^ 2 := by have := haR i; have := haR j; positivity
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg (aR i - aR j)]
  have hinvJ_eq : ∀ i j, 256 * invJ (a i) (a j) = (L i j) ^ 2 / (1 - L i j) ^ 3 := by
    intro i j
    change 256 * ((aR i ^ 2 * aR j ^ 2 * (aR i + aR j) ^ 2) /
        (16 ^ 2 * (aR i ^ 2 + aR i * aR j + aR j ^ 2) ^ 3)) =
      (aR i * aR j / (aR i + aR j) ^ 2) ^ 2 / (1 - aR i * aR j / (aR i + aR j) ^ 2) ^ 3
    have h1 : 0 < aR i + aR j := add_pos (haR i) (haR j)
    have h2 : 0 < aR i ^ 2 + aR i * aR j + aR j ^ 2 := by
      have := haR i; have := haR j; nlinarith
    have h3 : 1 - aR i * aR j / (aR i + aR j) ^ 2 =
        (aR i ^ 2 + aR i * aR j + aR j ^ 2) / (aR i + aR j) ^ 2 := by
      field_simp [h1.ne']
      ring
    rw [h3]
    field_simp [h1.ne', h2.ne']
    ring
  let P : ℕ → ℝ → ℝ := fun N x => ∑ k ∈ Finset.range N, ((k + 1 : ℝ) * (k + 2) / 2) * x ^ (k + 2)
  have hseq_nonneg : ∀ N : ℕ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * P N (L i j) := by
    intro N
    have hswap : ∑ i : Fin n, ∑ j : Fin n, c i * c j * P N (L i j) =
        ∑ k ∈ Finset.range N, ((k + 1 : ℝ) * (k + 2) / 2) *
          (∑ i : Fin n, ∑ j : Fin n, c i * c j * (L i j) ^ (k + 2)) := by
      simp_rw [P, Finset.mul_sum]
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ Finset.range N,
              c i * c j * (((k + 1 : ℝ) * (k + 2) / 2) * L i j ^ (k + 2))
          = ∑ i : Fin n, ∑ k ∈ Finset.range N, ∑ j : Fin n,
              c i * c j * (((k + 1 : ℝ) * (k + 2) / 2) * L i j ^ (k + 2)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k ∈ Finset.range N, ∑ i : Fin n, ∑ j : Fin n,
              c i * c j * (((k + 1 : ℝ) * (k + 2) / 2) * L i j ^ (k + 2)) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
    rw [hswap]
    refine Finset.sum_nonneg fun k _ => ?_
    exact mul_nonneg (by positivity) (psd_L_pow aR haR c (k + 2) (by omega))
  have htend : Tendsto (fun N : ℕ => ∑ i : Fin n, ∑ j : Fin n, c i * c j * P N (L i j))
      atTop (nhds (∑ i : Fin n, ∑ j : Fin n, c i * c j * (256 * invJ (a i) (a j)))) := by
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    rw [hinvJ_eq i j]
    exact (tendsto_partial_sum (hL_pos i j) (hL_le i j)).const_mul (c i * c j)
  have hlim : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * (256 * invJ (a i) (a j)) :=
    ge_of_tendsto' htend hseq_nonneg
  have hfactor : ∑ i : Fin n, ∑ j : Fin n, c i * c j * (256 * invJ (a i) (a j)) =
      256 * ∑ i : Fin n, ∑ j : Fin n, c i * c j * invJ (a i) (a j) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  linarith
