import OMAStatements.S_mo_460604

open Filter MeasureTheory ProbabilityTheory Real NormedSpace
open scoped BigOperators Topology ENNReal Nat

namespace OMA.Counter460604

open OMA.S_mo_460604

noncomputable def L (n : ℕ) : ℝ := Real.log ((n : ℝ) + 3)
noncomputable def W : ℕ → ℝ
  | 0 => 2
  | n + 1 => W n * (1 + 1 / L n)
noncomputable def a (n : ℕ) : ℝ := Real.sqrt (W n / L n)
noncomputable def Q (n : ℕ) : ℝ := W n - 2

lemma L_one (n : ℕ) : 1 ≤ L n := by
  unfold L
  rw [← Real.log_exp 1]
  apply Real.log_le_log (Real.exp_pos _)
  linarith [Real.exp_one_lt_d9, Nat.cast_nonneg (α := ℝ) n]

lemma L_pos (n : ℕ) : 0 < L n := lt_of_lt_of_le zero_lt_one (L_one n)

lemma L_mono : Monotone L := by
  intro i j hij
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 3)

lemma L_step (n : ℕ) : L (n+1) ≤ L n + 1 := by
  unfold L
  push_cast
  calc
    Real.log ((n : ℝ) + 1 + 3) ≤ Real.log (((n : ℝ) + 3) * Real.exp 1) := by
      apply Real.log_le_log (by positivity)
      have h := Real.add_one_le_exp (1 : ℝ)
      calc
        _ ≤ ((n : ℝ) + 3) * 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [h]) (by positivity)
    _ = _ := by rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]

lemma W_pos (n : ℕ) : 0 < W n := by
  induction n with
  | zero => norm_num [W]
  | succ n ih =>
    rw [W]
    have := L_pos n
    positivity

lemma a_sq (n : ℕ) : (a n)^2 = W n / L n := Real.sq_sqrt (by have := W_pos n; have := L_pos n; positivity)

lemma W_step (n : ℕ) : W (n+1) = W n + (a n)^2 := by
  rw [W, a_sq]
  ring

lemma W_mono : Monotone W := monotone_nat_of_le_succ fun n => by
  rw [W_step]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma a_mono : Monotone a := by
  apply monotone_nat_of_le_succ
  intro n
  unfold a
  apply Real.sqrt_le_sqrt
  have hn := L_pos n
  have hn' := L_pos (n+1)
  rw [div_le_div_iff₀ hn hn', W]
  calc
    W n * L (n+1) ≤ W n * (L n + 1) := mul_le_mul_of_nonneg_left (L_step n) (W_pos n).le
    _ = W n * (1 + 1 / L n) * L n := by field_simp

lemma sum_sq (n : ℕ) : ∑ i ∈ Finset.range n, (a i)^2 = Q n := by
  unfold Q
  induction n with
  | zero => simp [W]
  | succ n ih => rw [Finset.sum_range_succ, ih, W_step]; ring

lemma log_W (n : ℕ) : Real.log 2 + (n : ℝ)/(2*L n) ≤ Real.log (W n) ∧ Real.log (W n) ≤ ((n : ℝ)+1)*Real.log 2 := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    have hl := L_pos n
    have hu' : 1/L n ≤ 1 := (div_le_iff₀ hl).2 (by simpa using L_one n)
    have hp : 0 < 1 + 1/L n := by positivity
    have hlog := Real.log_le_log hp (show 1+1/L n ≤ 2 by linarith)
    have hlog' := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hlog'
    have hlow : 1/(2*L n) ≤ Real.log (1+1/L n) := by
      have hh : (1+1/L n)⁻¹ ≤ 1 - 1/(2*L n) := by
        rw [← one_div, div_le_iff₀ hp]
        field_simp
        nlinarith [L_one n]
      linarith
    rw [W, Real.log_mul (W_pos n).ne' hp.ne']
    constructor
    · push_cast
      calc
        _ ≤ Real.log 2 + ((n : ℝ)+1)/(2*L n) := by gcongr; exact L_mono (Nat.le_succ n)
        _ ≤ _ := by rw [add_div]; linarith [ih.1]
    · push_cast
      linarith [ih.2]

lemma cast_top : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
  tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop

lemma L_top : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp cast_top

lemma Lsq_lim : Tendsto (fun n => L n ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-3) 2 one_ne_zero).comp cast_top
  convert hh using 1
  ext n
  simp [L]

lemma w_over_l : Tendsto (fun n => W n / L n) atTop atTop := by
  have hh : Tendsto (fun n => L n ^ 2 / (n : ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Lsq_lim, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_pos (pow_pos (L_pos n) _) (Nat.cast_pos.mpr hn)
  have hinv := tendsto_inv_nhdsGT_zero.comp hh
  apply tendsto_atTop_mono' _ ?_ hinv
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change (L n ^ 2 / (n : ℝ))⁻¹ ≤ W n / L n
  have hL := L_pos n
  have he := Real.exp_le_exp.mpr (log_W n).1
  rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2), Real.exp_log (W_pos n)] at he
  have h := Real.add_one_le_exp ((n : ℝ) / (2*L n))
  rw [inv_div, div_le_div_iff₀ (sq_pos_of_pos hL) hL]
  field_simp at h
  nlinarith

lemma W_top : Tendsto W atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) w_over_l
  exact (div_le_iff₀ (L_pos n)).mpr (by nlinarith [mul_nonneg (W_pos n).le (sub_nonneg.mpr (L_one n))])

lemma Q_top : Tendsto Q atTop atTop := by
  change Tendsto (fun n => W n - 2) atTop atTop
  simp only [sub_eq_add_neg]
  exact tendsto_atTop_add_const_right atTop (-2) W_top

lemma log_log_pos {q : ℝ} (hq : Real.exp 1 < q) : 0 < Real.log (Real.log q) := by
  apply Real.log_pos
  simpa using Real.log_lt_log (Real.exp_pos 1) hq

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma log_two_lt : Real.log 2 < 1 := by
  have hh := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)
  norm_num at hh
  exact hh

lemma log_Q_dom {n : ℕ} (hq : Real.exp 1 < Q n) : Real.log (Real.log (Q n)) ≤ L n + Real.log (Real.log 2) := by
  have hp : 0 < Q n := (Real.exp_pos _).trans hq
  have h1 : 0 < Real.log (Q n) := Real.log_pos (by linarith [Real.add_one_le_exp (1:ℝ)])
  have hh := Real.log_le_log hp (show Q n ≤ W n by unfold Q; linarith)
  have hm : Real.log (Q n) ≤ ((n:ℝ)+3)*Real.log 2 := by linarith [(log_W n).2, log_two_pos]
  exact (Real.log_le_log h1 hm).trans_eq (Real.log_mul (by positivity) log_two_pos.ne')

lemma log_Q_ratio : Tendsto (fun n => Real.log (Real.log (Q n)) / L n) atTop (𝓝 1) := by
  have hlarge := (tendsto_atTop.1 Q_top) (Real.exp 1 + 1)
  have hW := (tendsto_atTop.1 W_top) 4
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcl : Tendsto (fun n => Real.log (4 * L n) / L n) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp L_top).const_mul (Real.log 4)
    have hh := h.add (hlog.comp L_top)
    simpa [Function.comp_def, Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (L_pos _).ne', div_eq_mul_inv, add_mul] using hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hcl) tendsto_const_nhds ?_ ?_
  · filter_upwards [hlarge, hW, eventually_ge_atTop (3:ℕ)] with n hn hv h3
    have hln := L_pos n
    have hvq : W n / 2 ≤ Q n := by unfold Q; linarith
    have hlow := Real.log_le_log (by positivity : 0 < W n / 2) hvq
    rw [Real.log_div (W_pos n).ne' (by norm_num : (2:ℝ) ≠ 0)] at hlow
    have hnum : ((n:ℝ)+3)/(4*L n) ≤ (n:ℝ)/(2*L n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hc : (3:ℝ) ≤ n := by exact_mod_cast h3
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hln.le]
    have h := Real.log_le_log (by positivity : 0 < ((n:ℝ)+3)/(4*L n)) (show _ ≤ Real.log (Q n) from by linarith [hnum, (log_W n).1])
    rw [Real.log_div (by positivity) (by positivity)] at h
    change 1 - Real.log (4 * L n) / L n ≤ _
    rw [le_div_iff₀ hln, sub_mul, one_mul, div_mul_cancel₀ _ hln.ne']
    exact h
  · filter_upwards [hlarge] with n hn
    apply (div_le_iff₀ (L_pos n)).2
    rw [one_mul]
    have hc := Real.log_neg log_two_pos log_two_lt
    linarith [log_Q_dom (show Real.exp 1 < Q n by linarith)]

lemma size_bound : ∀ᶠ n in atTop, a n ≤ Real.sqrt (Q n) / Real.sqrt (Real.log (Real.log (Q n))) := by
  let c := -Real.log (Real.log 2)
  have hc : 0 < c := neg_pos.mpr (Real.log_neg log_two_pos log_two_lt)
  filter_upwards [tendsto_atTop.1 w_over_l (2/c), tendsto_atTop.1 Q_top (Real.exp 1 + 1)] with n hn hq
  have hqn : Real.exp 1 < Q n := by linarith
  have hqp := (Real.exp_pos _).trans hqn
  have hl := L_pos n
  have hw := W_pos n
  have hs : 2 * L n ≤ W n * c := (div_le_div_iff₀ hc hl).1 hn
  have hlog : Real.log (Real.log (Q n)) ≤ L n - c := by
    simpa [c] using log_Q_dom hqn
  rw [← Real.sqrt_div hqp.le]
  apply Real.sqrt_le_sqrt
  apply (div_le_div_iff₀ hl (log_log_pos hqn)).2
  calc
    _ ≤ W n * (L n - c) := mul_le_mul_of_nonneg_left hlog hw.le
    _ ≤ Q n * L n := by
      unfold Q
      linear_combination hs

lemma sum_four (n : ℕ) : W n ^ 2 - 4 ≤ 3 * L n * (∑ i ∈ Finset.range n, (a i)^4) := by
  induction n with
  | zero => norm_num [W]
  | succ n ih =>
    have hs : (a n)^2 ≤ W n := by
      rw [a_sq, div_le_iff₀ (L_pos n)]
      nlinarith [mul_nonneg (W_pos n).le (sub_nonneg.mpr (L_one n))]
    have hfac : W n = L n * (a n)^2 := by rw [a_sq, mul_comm, div_mul_cancel₀ _ (L_pos n).ne']
    have hstep : W (n+1)^2 - W n ^ 2 ≤ 3 * L n * (a n)^4 := by
      rw [W_step]
      nlinarith [mul_nonneg (sq_nonneg (a n)) (sub_nonneg.mpr hs), congrArg (fun x : ℝ => x*(a n)^2) hfac]
    have hnon : 0 ≤ ∑ i ∈ Finset.range (n+1), (a i)^4 := by positivity
    have hcmp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (L_mono (Nat.le_succ n)) (by norm_num : (0:ℝ)≤3)) hnon
    rw [Finset.sum_range_succ] at hcmp ⊢
    linarith

lemma cosh_gap (x : ℝ) : cosh x + x ^ 4 / 12 ≤ Real.exp (x^2/2) := by
  let f : ℕ → ℝ := fun i => x ^ (2*i) / ↑(2*i)!
  let g : ℕ → ℝ := fun i => (x^2/2)^i / ↑(i.factorial)
  have hf : HasSum f (cosh x) := Real.hasSum_cosh x
  have hg : HasSum g (Real.exp (x^2/2)) := by
    rw [Real.exp_eq_exp_ℝ, exp_eq_tsum ℝ]
    simp only [smul_eq_mul, inv_mul_eq_div]
    exact (Real.summable_pow_div_factorial (x^2/2)).hasSum
  have hs := (hg.sub hf).summable
  have hnon (i : ℕ) : 0 ≤ g i - f i := by
    apply sub_nonneg.mpr
    simp only [f, g, div_pow, pow_mul, div_div]
    gcongr
    norm_cast
    exact Nat.two_pow_mul_factorial_le_factorial_two_mul _
  have h := hs.le_tsum 2 (fun i _ => hnon i)
  rw [(hg.sub hf).tsum_eq] at h
  norm_num [f,g] at h
  nlinarith

lemma log_cosh_gap {x : ℝ} (hx : x^2 ≤ 4) : Real.log (Real.cosh x) ≤ x^2/2 - x^4/108 := by
  have he : Real.exp (x^2/2) ≤ 9 := by
    apply (Real.exp_le_exp.mpr (show x^2/2 ≤ 1+1 by linarith)).trans
    rw [Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hpos := Real.exp_pos (x^2/2)
  have hc := Real.cosh_pos x
  have h := Real.log_le_sub_one_of_pos (div_pos hc hpos)
  rw [Real.log_div hc.ne' hpos.ne', Real.log_exp] at h
  have hm : x^4/108 * Real.exp (x^2/2) ≤ x^4/12 := by
    calc
      _ ≤ x^4/108 * 9 := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have hh : Real.cosh x / Real.exp (x^2/2) ≤ 1 - x^4/108 := by
    apply (div_le_iff₀ hpos).mpr
    linarith [cosh_gap x]
  linarith

abbrev Ω := ℕ → Bool
noncomputable def half : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
noncomputable def ν : Measure Bool := bernoulliMeasure true false half
noncomputable instance : IsProbabilityMeasure ν := by unfold ν; infer_instance
noncomputable def P : Measure Ω := Measure.infinitePi (fun _ => ν)
noncomputable instance : IsProbabilityMeasure P := by unfold P; infer_instance
noncomputable def g (i : ℕ) (b : Bool) : ℝ := if b then a i else -a i
noncomputable def X (i : ℕ) (ω : Ω) : ℝ := g i (ω i)

lemma g_meas (i : ℕ) : Measurable (g i) := Measurable.of_discrete

lemma X_meas (i : ℕ) : Measurable (X i) := (g_meas i).comp (measurable_pi_apply i)

lemma X_indep : iIndepFun X P := by
  exact iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := g) g_meas

lemma X_int (i : ℕ) (f : ℝ → ℝ) : (∫ ω, f (X i ω) ∂P) = (f (a i) + f (-a i))/2 := by
  let F : Bool → ℝ := fun b => f (g i b)
  change (∫ ω : Ω, F (ω i) ∂P) = _
  have hm : Measurable (fun ω : Ω => ω i) := measurable_pi_apply i
  have hF : Measurable F := Measurable.of_discrete
  rw [← integral_map (f := F) hm.aemeasurable hF.aestronglyMeasurable]
  rw [P, Measure.infinitePi_map_eval, ν, integral_bernoulliMeasure]
  simp [half, F, g]
  ring

lemma X_abs (i : ℕ) (ω : Ω) : |X i ω| = a i := by
  have ha : 0 ≤ a i := Real.sqrt_nonneg _
  cases h : ω i <;> simp [X,g,h,abs_of_nonneg ha]

lemma X_lp (i : ℕ) : MemLp (X i) 2 P := by
  apply MemLp.of_bound (X_meas i).aestronglyMeasurable (a i)
  exact ae_of_all _ (fun ω => by rw [Real.norm_eq_abs, X_abs])

lemma X_int_sq (i : ℕ) : Integrable (fun ω => (X i ω)^2) P := by
  apply (MemLp.of_bound (p := 1) ((X_meas i).pow_const 2).aestronglyMeasurable ((a i)^2) ?_).integrable (by norm_num)
  exact ae_of_all _ (fun ω => by rw [Real.norm_eq_abs, abs_pow, X_abs])

lemma X_zero (i : ℕ) : (∫ ω, X i ω ∂P) = 0 := by
  simpa using X_int i id

lemma X_sum (n : ℕ) : (∑ i ∈ Finset.range n, X i) = S X n := by
  ext ω
  simp [S, Finset.sum_apply]

lemma X_sum_meas (n : ℕ) : Measurable (S X n) :=
  Finset.measurable_sum _ (fun i _ => X_meas i)

lemma X_var (n : ℕ) : s2 P X n = Q n := by
  have hs : (∫ ω : Ω, S X n ω ∂P) = 0 := by
    unfold S
    rw [integral_finsetSum]
    · simp [X_zero]
    · exact fun i _ => (X_lp i).integrable (by norm_num)
  change (∫ ω : Ω, (S X n ω)^2 ∂P) = Q n
  rw [← variance_of_integral_eq_zero (X_sum_meas n).aemeasurable hs, ← X_sum,
    IndepFun.variance_sum (fun i _ => X_lp i) (fun i _ j _ hij => X_indep.indepFun hij), ← sum_sq n]
  apply Finset.sum_congr rfl
  intro i _
  rw [variance_of_integral_eq_zero (X_meas i).aemeasurable (X_zero i), X_int i (fun x => x^2)]
  ring

lemma X_square (n : ℕ) (ω : Ω) : V X n ω = Q n := by
  rw [← sum_sq n]
  apply Finset.sum_congr rfl
  intro i _
  cases h : ω i <;> simp [X,g,h]

lemma X_mgf (n : ℕ) (t : ℝ) : mgf (S X n) P t = ∏ i ∈ Finset.range n, Real.cosh (t * a i) := by
  rw [← X_sum, X_indep.mgf_sum X_meas]
  apply Finset.prod_congr rfl
  intro i hi
  rw [mgf, X_int i (fun x => Real.exp (t*x)), Real.cosh_eq, mul_neg]

lemma X_expInt (n : ℕ) (t : ℝ) : Integrable (fun ω => Real.exp (t * S X n ω)) P := by
  rw [← X_sum]
  exact X_indep.integrable_exp_mul_sum X_meas (fun i _ => by
    have hm := Real.continuous_exp.measurable.comp ((measurable_const (a := t)).mul (X_meas i))
    apply (MemLp.of_bound (p := 1) hm.aestronglyMeasurable (Real.exp (t*a i) + Real.exp (t*(-a i))) ?_).integrable (by norm_num)
    exact ae_of_all _ (fun ω => by cases h : ω i <;> simp [X,g,h,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _), (Real.exp_pos _).le]))

noncomputable def t (n : ℕ) : ℝ := Real.sqrt (2*L n/W n)
noncomputable def T (n : ℕ) : ℝ := W n * t n

lemma t_nonneg (n : ℕ) : 0 ≤ t n := Real.sqrt_nonneg _
lemma t_sq (n : ℕ) : t n ^ 2 = 2*L n/W n := Real.sq_sqrt (by have := L_pos n; have := W_pos n; positivity)
lemma tT (n : ℕ) : t n * T n = 2*L n := by
  have h := W_pos n
  calc
    _ = W n * t n ^ 2 := by unfold T; ring
    _ = _ := by rw [t_sq]; field_simp

lemma T_sq (n : ℕ) : T n ^ 2 = 2 * W n * L n := by
  unfold T
  rw [mul_pow, t_sq]
  have h := W_pos n
  field_simp

lemma t_a_bound {i n : ℕ} (hi : i < n) : (t n * a i)^2 ≤ 4 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hi)
  have ha : a i ≤ a j := a_mono (Nat.le_of_lt_succ hi)
  have hsq : (a i)^2 ≤ (a j)^2 := by gcongr; exact Real.sqrt_nonneg _
  have hL := L_pos j
  have hW := W_pos (j+1)
  rw [mul_pow, t_sq]
  calc
    _ ≤ (2*L (j+1)/W (j+1)) * (a j)^2 := mul_le_mul_of_nonneg_left hsq (by have := L_pos (j+1); positivity)
    _ ≤ 4 := by
      rw [a_sq, div_mul_div_comm, div_le_iff₀ (mul_pos hW hL)]
      have hh : L (j+1) ≤ 2*L j := by linarith [L_step j, L_one j]
      have hv := W_mono (Nat.le_succ j)
      nlinarith [mul_nonneg (W_pos j).le (sub_nonneg.mpr hh), mul_nonneg hL.le (sub_nonneg.mpr hv)]

lemma X_mgf_bound : ∀ᶠ n in atTop, mgf (S X n) P (t n) ≤ Real.exp ((1-1/108)*L n) := by
  filter_upwards [tendsto_atTop.1 W_top 4] with n hn
  rw [X_mgf]
  calc
    _ ≤ ∏ i ∈ Finset.range n, Real.exp ((t n * a i)^2/2 - (t n * a i)^4/108) := by
      apply Finset.prod_le_prod (fun i _ => (Real.cosh_pos _).le)
      intro i hi
      simpa only [Real.exp_log (Real.cosh_pos _)] using Real.exp_le_exp.mpr (log_cosh_gap (t_a_bound (Finset.mem_range.mp hi)))
    _ ≤ _ := by
      rw [← Real.exp_sum, Real.exp_le_exp]
      simp_rw [Finset.sum_sub_distrib, mul_pow, ← Finset.sum_div, ← Finset.mul_sum, sum_sq]
      have hs : t n ^ 2 * Q n / 2 ≤ L n := by
        rw [t_sq, div_mul_eq_mul_div, div_div, div_le_iff₀ (by have := W_pos n; positivity)]
        unfold Q
        nlinarith [L_pos n]
      have h4 : L n ≤ t n ^ 4 * ∑ i ∈ Finset.range n, (a i)^4 := by
        rw [show t n ^ 4 = (t n ^ 2)^2 by ring, t_sq, div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos (W_pos n))]
        have hW2 : 16 ≤ W n ^ 2 := by nlinarith
        have h1 : 3 * W n^2 ≤ 4 * (W n^2 - 4) := by linarith
        have h2 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (sum_four n) (by norm_num : (0:ℝ)≤4))) (L_pos n).le
        linear_combination (norm := ring_nf) h2 / 3
        norm_num
      linarith

lemma tail_step (e : ℝ) (he : e = 1 ∨ e = -1) : ∀ᵐ ω : Ω ∂P, ∀ᶠ n in atTop, e * S X n ω ≤ (1-1/432)*T n := by
  let E : ℕ → Set Ω := fun n => {ω | (1-1/432)*T n < e * S X n ω}
  let b : ℕ → ℝ := fun n => ((n : ℝ)+3) ^ (-(1+1/216) : ℝ)
  have hbound : ∀ᶠ n in atTop, P.real (E n) ≤ b n := by
    filter_upwards [X_mgf_bound] with n hn
    have hI : Integrable (fun ω => Real.exp (t n * (e * S X n ω))) P := by
      simpa only [mul_assoc] using X_expInt n (t n * e)
    have hm : mgf (fun ω => e * S X n ω) P (t n) = mgf (S X n) P (t n) := by
      have hrel : mgf (fun ω => e * S X n ω) P (t n) = mgf (S X n) P (t n * e) := by
        simp only [mgf, mul_assoc]
      rw [hrel, X_mgf, X_mgf]
      rcases he with rfl | rfl
      · simp
      · simp [Real.cosh_neg]
    have hh := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω => e * S X n ω) ((1-1/432)*T n) (t_nonneg n) hI
    rw [hm] at hh
    have hsub : E n ⊆ {ω | (1-1/432)*T n ≤ e * S X n ω} := by
      intro ω hw
      exact (show (1-1/432)*T n < e * S X n ω from hw).le
    calc
      _ ≤ P.real {ω | (1-1/432)*T n ≤ e * S X n ω} := measureReal_mono hsub
      _ ≤ _ := hh
      _ ≤ Real.exp (-(t n)*((1-1/432)*T n)) * Real.exp ((1-1/108)*L n) := mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
      _ = b n := by
        dsimp [b]
        rw [← Real.exp_add, Real.rpow_def_of_pos (by positivity : 0 < (n : ℝ)+3)]
        congr 1
        change -(t n)*((1-1/432)*T n) + (1-1/108)*L n = L n * (-(1+1/216))
        linear_combination (-(1-1/432))*tT n
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  have hs : Summable b := by
    have h := Real.summable_nat_rpow.mpr (show (-(1+1/216) : ℝ) < -1 by norm_num)
    simpa only [b, Nat.cast_add, Nat.cast_ofNat] using (summable_nat_add_iff 3).2 h
  have hs' : Summable (fun n => P.real (E n)) := by
    apply (summable_nat_add_iff N).mp
    exact Summable.of_nonneg_of_le (fun n => ENNReal.toReal_nonneg) (fun n => hN (n+N) (by omega)) ((summable_nat_add_iff N).2 hs)
  have htop : (∑' n, P (E n)) ≠ ⊤ := by
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)] using hs'.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem htop] with ω hw
  exact hw.mono (fun n hn => le_of_not_gt hn)

lemma denom_compare : ∀ᶠ n in atTop, (1-1/432)*T n ≤ (1-1/864)*Real.sqrt (2*Q n*Real.log (Real.log (Q n))) := by
  have hratio : Tendsto (fun n => Q n / W n) atTop (𝓝 1) := by
    have hh := (tendsto_inv_atTop_zero.comp W_top).const_mul (2:ℝ)
    have hh' : Tendsto (fun n => 1 - 2 * (W n)⁻¹) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hh
    refine hh'.congr (fun n => ?_)
    have hv := W_pos n
    unfold Q
    field_simp
  have hm := hratio.mul log_Q_ratio
  have hc : ((1-1/432)/(1-1/864) : ℝ)^2 < 1*1 := by norm_num
  have he := hm.eventually (eventually_gt_nhds hc)
  have hq := tendsto_atTop.1 Q_top (Real.exp 1 + 1)
  filter_upwards [he,hq] with n hn hqn
  have hv := W_pos n
  have hl := L_pos n
  have hq' : Real.exp 1 < Q n := by linarith
  have hqp := (Real.exp_pos _).trans hq'
  have hlog := log_log_pos hq'
  have hnon : 0 ≤ 2*Q n*Real.log (Real.log (Q n)) := by positivity
  have hn' : ((1-1/432)/(1-1/864) : ℝ)^2 < Q n/W n * (Real.log (Real.log (Q n))/L n) := hn
  rw [div_mul_div_comm, lt_div_iff₀ (mul_pos hv hl)] at hn'
  have hs : ((1-1/432)*T n)^2 ≤ ((1-1/864)*Real.sqrt (2*Q n*Real.log (Real.log (Q n))))^2 := by
    rw [mul_pow, T_sq, mul_pow, Real.sq_sqrt hnon]
    norm_num at hn' ⊢
    linarith
  exact le_of_sq_le_sq hs (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

lemma ratio_bound (e : ℝ) (he : e = 1 ∨ e = -1) : ∀ᵐ ω : Ω ∂P, ∀ᶠ n in atTop, e * R X n ω ≤ 1-1/864 := by
  filter_upwards [tail_step e he] with ω ht
  filter_upwards [ht, denom_compare, tendsto_atTop.1 Q_top (Real.exp 1 + 1)] with n hn hc hq
  have hp : Real.exp 1 < Q n := by linarith
  have hq' := (Real.exp_pos _).trans hp
  have hl := log_log_pos hp
  rw [R, X_square, ← mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).2 (hn.trans hc)

end OMA.Counter460604

open OMA.Counter460604 OMA.S_mo_460604

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460604.main) := by
  intro h
  have hcon := h Ω P X X_meas X_indep (fun i => ⟨(X_lp i).integrable (by norm_num), X_zero i⟩) X_int_sq (by
    simp only [s, X_var]
    exact Real.tendsto_sqrt_atTop.comp Q_top) (by
    apply ae_of_all
    intro ω
    filter_upwards [size_bound] with n hn
    simpa only [M, s, X_var, X_abs] using hn)
  obtain ⟨ω, hw, ht, hb⟩ := (hcon.and ((ratio_bound 1 (Or.inl rfl)).and (ratio_bound (-1) (Or.inr rfl)))).exists
  have hlower : ∀ᶠ n in atTop, -(1-1/864 : ℝ) ≤ R X n ω := by
    filter_upwards [hb] with n hn
    linarith
  have hupper : ∀ᶠ n in atTop, R X n ω ≤ 1-1/864 := by simpa using ht
  have hlim := limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hlower) hupper
  rw [hw] at hlim
  norm_num at hlim
