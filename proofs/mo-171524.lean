import OMAStatements.S_mo_171524

open OMA.S_mo_171524 MeasureTheory Polynomial
open scoped BigOperators

noncomputable def omaA (j : ℕ) : ℝ := Real.pi * ((j + 1 : ℕ) : ℝ) ^ 2

noncomputable def omaTerm (j : ℕ) (u : ℝ) : ℝ :=
  (4 * omaA j ^ 2 * Real.exp (9 * u / 2) - 6 * omaA j * Real.exp (5 * u / 2)) *
    Real.exp (-omaA j * Real.exp (2 * u))

lemma oma_a_ge (j : ℕ) : (j : ℝ) + 1 ≤ omaA j := by
  have hp := Real.pi_gt_three
  have hj : (0 : ℝ) ≤ j := by positivity
  unfold omaA
  push_cast
  nlinarith [mul_nonneg (show 0 ≤ Real.pi - 1 by linarith) (sq_nonneg ((j : ℝ) + 1)), sq_nonneg (j : ℝ)]

lemma oma_term_pos (j : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < omaTerm j u := by
  have ha : 3 / 2 < omaA j := by
    have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j + 1 by omega)
    have hp := Real.pi_gt_three
    calc
      3 / 2 < Real.pi := by linarith
      _ = Real.pi * 1 ^ 2 := by ring
      _ ≤ omaA j := by unfold omaA; gcongr
  have hb : Real.exp (5 * u / 2) ≤ Real.exp (9 * u / 2) := Real.exp_le_exp.mpr (by linarith)
  have hc : 0 < 4 * omaA j - 6 := by linarith
  have hd : 0 < omaA j := by linarith
  unfold omaTerm
  apply mul_pos _ (Real.exp_pos _)
  calc
    0 < (omaA j * (4 * omaA j - 6)) * Real.exp (5 * u / 2) := by positivity
    _ = 4 * omaA j ^ 2 * Real.exp (5 * u / 2) - 6 * omaA j * Real.exp (5 * u / 2) := by ring
    _ ≤ _ := by gcongr

lemma oma_term_bound (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    omaTerm j u ≤ (96 / ((j : ℝ) + 1) ^ 2) * Real.exp (-2 * u) := by
  have hj : 0 < (j : ℝ) + 1 := by positivity
  have ha : 0 < omaA j := hj.trans_le (oma_a_ge j)
  have hv : 0 < omaA j * Real.exp (2 * u) := by positivity
  have hpow : (omaA j * Real.exp (2 * u)) ^ 4 / 24 ≤ Real.exp (omaA j * Real.exp (2 * u)) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp _ hv.le 4
  have hinv : Real.exp (-omaA j * Real.exp (2 * u)) ≤
      24 / (omaA j * Real.exp (2 * u)) ^ 4 := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hv 4)).2
    rw [one_mul, mul_comm 24]
    exact (div_le_iff₀ (show (0 : ℝ) < 24 by norm_num)).1 hpow
  calc
    omaTerm j u ≤ (4 * omaA j ^ 2 * Real.exp (9 * u / 2)) * Real.exp (-omaA j * Real.exp (2 * u)) := by
      unfold omaTerm
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
    _ ≤ (4 * omaA j ^ 2 * Real.exp (9 * u / 2)) * (24 / (omaA j * Real.exp (2 * u)) ^ 4) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (96 / omaA j ^ 2) * Real.exp (-(7 * u / 2)) := by
      rw [mul_pow]
      have he : Real.exp (9 * u / 2) = Real.exp (-(7 * u / 2)) * Real.exp (2 * u) ^ 4 := by
        rw [show 9 * u / 2 = -(7 * u / 2) + ((2 * u + 2 * u) + (2 * u + 2 * u)) by ring]
        simp only [Real.exp_add]
        ring
      rw [he]
      field_simp [ha.ne', Real.exp_ne_zero] <;> ring
    _ ≤ _ := by
      apply mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; exact oma_a_ge j))
      · exact Real.exp_le_exp.mpr (by linarith)
      · positivity
      · positivity

lemma oma_summable_bound : Summable (fun j : ℕ => 96 / ((j : ℝ) + 1) ^ 2) := by
  have hs := Real.summable_one_div_nat_pow.mpr (show 1 < 2 by omega)
  have hs' := (summable_nat_add_iff 1).2 hs
  simpa [div_eq_mul_inv, Nat.cast_add] using hs'.mul_left (96 : ℝ)

lemma oma_summable {u : ℝ} (hu : 0 ≤ u) : Summable (fun j => omaTerm j u) := by
  apply (oma_summable_bound.mul_right (Real.exp (-2 * u))).of_nonneg_of_le
  · exact fun j => (oma_term_pos j hu).le
  · exact fun j => oma_term_bound j hu

lemma oma_kernel_pos {u : ℝ} (hu : 0 ≤ u) : 0 < kernel u := by
  change 0 < ∑' j, omaTerm j u
  exact (oma_term_pos 0 hu).trans_le ((oma_summable hu).le_tsum 0 (fun j _ => (oma_term_pos j hu).le))

lemma oma_kernel_bound {u : ℝ} (hu : 0 ≤ u) :
    kernel u ≤ (∑' j : ℕ, 96 / ((j : ℝ) + 1) ^ 2) * Real.exp (-2 * u) := by
  rw [← tsum_mul_right]
  exact (oma_summable hu).tsum_le_tsum (fun j => oma_term_bound j hu)
    (oma_summable_bound.mul_right _)

lemma oma_kernel_ae : AEStronglyMeasurable kernel (volume.restrict (Set.Ioi (0 : ℝ))) := by
  change AEStronglyMeasurable (fun u => ∑' j, omaTerm j u) _
  have hc (j : ℕ) : Continuous (omaTerm j) := by unfold omaTerm; fun_prop
  exact (Measurable.tsum (fun j => (hc j).measurable)).aestronglyMeasurable

lemma oma_moment_int (n : ℕ) : IntegrableOn (fun u : ℝ => u ^ n * kernel u) (Set.Ioi 0) := by
  let C : ℝ := ∑' j : ℕ, 96 / ((j : ℝ) + 1) ^ 2
  have hC : 0 ≤ C := tsum_nonneg (fun _ => by positivity)
  have hi := (integrableOn_exp_neg_Ioi 0).const_mul ((n.factorial : ℝ) * C)
  refine hi.mono' ((by fun_prop : Measurable (fun u : ℝ => u ^ n)).aestronglyMeasurable.mul oma_kernel_ae) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  have hu' : 0 ≤ u := le_of_lt hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu' _) (oma_kernel_pos hu').le)]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp := (div_le_iff₀ hf).1 (Real.pow_div_factorial_le_exp _ hu' n)
  calc
    u ^ n * kernel u ≤ (Real.exp u * n.factorial) * (C * Real.exp (-2 * u)) :=
      mul_le_mul hp (oma_kernel_bound hu') (oma_kernel_pos hu').le (by positivity)
    _ = _ := by
      change _ = ((n.factorial : ℝ) * C) * Real.exp (-u)
      rw [show -u = u + -2 * u by ring, Real.exp_add]
      ring

lemma oma_moment_lower {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * R ^ n ≤ moment n := by
  have hsub : Set.Ioi R ⊆ Set.Ioi 0 := fun u (hu : R < u) => hR.trans hu
  have hi0 : IntegrableOn kernel (Set.Ioi (0 : ℝ)) := by simpa using oma_moment_int 0
  have hiR := hi0.mono_set hsub
  have ha : 0 ≤ᵐ[volume.restrict (Set.Ioi R)] kernel := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u (hu : R < u)
    exact (oma_kernel_pos (hR.trans hu).le).le
  have hp : 0 < ∫ u in Set.Ioi R, kernel u := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae ha hiR).2
    have he : Function.support kernel ∩ Set.Ioi R = Set.Ioi R := by
      apply Set.inter_eq_right.mpr
      intro u (hu : R < u)
      exact (oma_kernel_pos (hR.trans hu).le).ne'
    rw [he, Real.volume_Ioi]
    simp
  refine ⟨2 * (∫ u in Set.Ioi R, kernel u), by positivity, fun n => ?_⟩
  have hm : (∫ u in Set.Ioi R, R ^ n * kernel u) ≤ ∫ u in Set.Ioi R, u ^ n * kernel u :=
    setIntegral_mono_on (hiR.const_mul _) ((oma_moment_int n).mono_set hsub) measurableSet_Ioi
      (fun u (hu : R < u) => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hu.le _) (oma_kernel_pos (hR.trans hu).le).le)
  rw [integral_const_mul] at hm
  have hrest : (∫ u in Set.Ioi R, u ^ n * kernel u) ≤ ∫ u in Set.Ioi (0 : ℝ), u ^ n * kernel u := by
    apply setIntegral_mono_set (oma_moment_int n)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u (hu : 0 < u)
      exact mul_nonneg (pow_nonneg hu.le _) (oma_kernel_pos hu.le).le
    · exact Filter.Eventually.of_forall hsub
  unfold moment
  rw [mul_assoc, mul_comm (∫ u in Set.Ioi R, kernel u) (R ^ n)]
  exact mul_le_mul_of_nonneg_left (hm.trans hrest) (by norm_num)

lemma oma_moment_pos (n : ℕ) : 0 < moment n := by
  obtain ⟨c, hc, hl⟩ := oma_moment_lower (show (0 : ℝ) < 1 by norm_num)
  exact hc.trans_le (by simpa using hl n)

lemma oma_coeff (n k : ℕ) : (eSection n).coeff k = if k ≤ n then coeffE k else 0 := by
  classical
  rw [eSection, Polynomial.finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

lemma oma_norm_coeff (n : ℕ) : ‖coeffE n‖ = moment n / n.factorial := by
  rw [coeffE, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (oma_moment_pos n)]
  simp

lemma oma_prod_bound {b : ℝ} (hb : 0 ≤ b) (s : Multiset ℂ)
    (hs : ∀ r ∈ s, b ≤ ‖r‖) : b ^ s.card ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.prod_cons, norm_mul, pow_succ']
    exact mul_le_mul (hs a (by simp)) (ih (fun r hr => hs r (by simp [hr]))) (by positivity) (by positivity)

lemma oma_small_root {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n)
    (hbig : moment 0 < ε ^ n * moment n) :
    ∃ z : ℂ, ‖z‖ < ε ∧ (eSection n).IsRoot ((n : ℂ) * z) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hm := oma_moment_pos n
  have hc : coeffE n ≠ 0 := by
    intro he
    have hh := oma_norm_coeff n
    rw [he, norm_zero] at hh
    exact (div_pos hm hf).ne' hh.symm
  have hd : (eSection n).natDegree = n := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [oma_coeff, if_neg (not_le_of_gt hk)]
    · apply le_natDegree_of_ne_zero
      rwa [oma_coeff, if_pos le_rfl]
  have hne : eSection n ≠ 0 := by
    intro he
    have hh := congrArg (fun p : Polynomial ℂ => p.coeff n) he
    simp [oma_coeff] at hh
    exact hc hh
  have hsplit : (eSection n).Splits := IsAlgClosed.splits _
  have hcard := hsplit.natDegree_eq_card_roots
  have hlc : (eSection n).leadingCoeff = coeffE n := by
    rw [leadingCoeff, hd, oma_coeff, if_pos le_rfl]
  have heq := congrArg norm hsplit.coeff_zero_eq_leadingCoeff_mul_prod_roots
  rw [oma_coeff, if_pos (Nat.zero_le _), hlc, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, oma_norm_coeff, oma_norm_coeff, Nat.factorial_zero, Nat.cast_one, div_one] at heq
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  by_contra! hz
  have hroots : ∀ r ∈ (eSection n).roots, ε * n ≤ ‖r‖ := by
    intro r hr
    have he : (n : ℂ) * (r / (n : ℂ)) = r := by field_simp
    have hr' : (eSection n).IsRoot ((n : ℂ) * (r / (n : ℂ))) := by
      rw [he]
      exact (mem_roots hne).1 hr
    have ha : ε ≤ ‖r / (n : ℂ)‖ := le_of_not_gt (fun hlt => hz _ hlt hr')
    rw [norm_div, Complex.norm_natCast] at ha
    exact (le_div_iff₀ hnR).1 ha
  have hprod := oma_prod_bound (b := ε * n) (by positivity) _ hroots
  rw [← hcard, hd, mul_pow] at hprod
  have hf' : (n.factorial : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have hineq : ε ^ n * moment n ≤ moment 0 := by
    calc
      ε ^ n * moment n = (moment n / n.factorial) * (ε ^ n * n.factorial) := by field_simp
      _ ≤ (moment n / n.factorial) * (ε ^ n * (n : ℝ) ^ n) := by gcongr
      _ ≤ (moment n / n.factorial) * ‖(eSection n).roots.prod‖ :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = moment 0 := heq.symm
  exact (not_le_of_gt hbig) hineq

lemma oma_zero_cluster : (0 : ℂ) ∈ zeroCluster eSection (fun _ => True) := by
  rw [zeroCluster, Set.mem_iInter]
  intro N
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨c, hc, hl⟩ := oma_moment_lower (R := 2 / ε) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (moment 0 / c)
  let n := max (N + 1) M
  have hn : 0 < n := (Nat.succ_pos N).trans_le (le_max_left _ _)
  have hp (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [show (0 : ℝ) ≤ k by positivity]
  have hbig : moment 0 < ε ^ n * moment n := by
    calc
      moment 0 < (M : ℝ) * c := (div_lt_iff₀ hc).1 hM
      _ ≤ (2 : ℝ) ^ n * c := by
        apply mul_le_mul_of_nonneg_right _ hc.le
        refine (le_trans (by linarith : (M : ℝ) ≤ (M : ℝ) + 1) (hp M)).trans ?_
        exact pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
      _ = ε ^ n * (c * (2 / ε) ^ n) := by
        rw [mul_left_comm (ε ^ n) c, ← mul_pow, show ε * (2 / ε) = 2 by field_simp, mul_comm]
      _ ≤ ε ^ n * moment n := mul_le_mul_of_nonneg_left (hl n) (by positivity)
  obtain ⟨z, hz, hr⟩ := oma_small_root hε hn hbig
  exact ⟨z, ⟨n, (Nat.le_succ N).trans (le_max_left _ _), trivial, hr⟩, by simpa [dist_eq_norm, norm_sub_rev] using hz⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_171524.main) := by
  intro h
  have hq : questionOne := by simpa only [Bool.false_eq_true, if_false] using h false
  have hz := oma_zero_cluster
  rw [questionOne] at hq
  rw [hq] at hz
  simp [eLocus] at hz