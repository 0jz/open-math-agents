import OMAStatements.S_mo_73015

open MeasureTheory OMA.S_mo_73015

private lemma abs_integral_sub_pow_le {a t : ℝ} {k : ℕ} {M : ℝ} (hM0 : 0 ≤ M) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume a t)
    (hf_bd : ∀ u ∈ Set.uIcc a t, |f u| ≤ M * |u - a| ^ k) :
    |∫ u in a..t, f u| ≤ M * |t - a| ^ (k + 1) / (k + 1 : ℝ) := by
  have h1 : |∫ u in a..t, f u| ≤ |∫ u in a..t, (M * |u - a| ^ k)| := by
    calc |∫ u in a..t, f u|
        ≤ |∫ u in a..t, (|f u|)| := by
          simpa [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_abs_integral_norm (f := f) (a := a) (b := t)
      _ ≤ |∫ u in a..t, (M * |u - a| ^ k)| := by
          rcases le_total a t with hat | hta
          · have hmono : (∫ u in a..t, |f u|) ≤ ∫ u in a..t, (M * |u - a| ^ k) := by
              refine intervalIntegral.integral_mono_on hat hf_int.norm ?_ fun u hu => ?_
              · exact (continuous_const.mul
                  ((continuous_id.sub continuous_const).abs.pow k)).intervalIntegrable a t
              · exact hf_bd u (Set.uIcc_of_le hat ▸ hu)
            have hnn1 : 0 ≤ ∫ u in a..t, |f u| :=
              intervalIntegral.integral_nonneg hat fun u _ => abs_nonneg _
            have hnn2 : 0 ≤ ∫ u in a..t, (M * |u - a| ^ k) := le_trans hnn1 hmono
            rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
            exact hmono
          · rw [intervalIntegral.integral_symm t a, abs_neg,
              intervalIntegral.integral_symm t a (f := fun u => M * |u - a| ^ k), abs_neg]
            have hmono : (∫ u in t..a, |f u|) ≤ ∫ u in t..a, (M * |u - a| ^ k) := by
              refine intervalIntegral.integral_mono_on hta hf_int.symm.norm ?_ fun u hu => ?_
              · exact (continuous_const.mul
                  ((continuous_id.sub continuous_const).abs.pow k)).intervalIntegrable t a
              · exact hf_bd u (Set.uIcc_of_ge hta ▸ hu)
            have hnn1 : 0 ≤ ∫ u in t..a, |f u| :=
              intervalIntegral.integral_nonneg hta fun u _ => abs_nonneg _
            have hnn2 : 0 ≤ ∫ u in t..a, (M * |u - a| ^ k) := le_trans hnn1 hmono
            rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
            exact hmono
  have hint : |∫ u in a..t, (M * |u - a| ^ k)| = M * |t - a| ^ (k + 1) / (k + 1 : ℝ) := by
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hM0]
    have hpow : |∫ u in a..t, |u - a| ^ k| = |t - a| ^ (k + 1) / (k + 1 : ℝ) := by
      rcases le_total a t with hat | hta
      · have heq : Set.EqOn (fun u => |u - a| ^ k) (fun u => (u - a) ^ k) (Set.uIcc a t) := by
          intro u hu
          rw [Set.uIcc_of_le hat, Set.mem_Icc] at hu
          dsimp only
          rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
        rw [intervalIntegral.integral_congr heq]
        have hd : ∀ u ∈ Set.uIcc a t,
            HasDerivAt (fun x => (x - a) ^ (k + 1) / (k + 1 : ℝ)) ((u - a) ^ k) u := by
          intro u _
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have h := ((hasDerivAt_id u).sub_const a).pow (k + 1)
          refine (h.div_const ((k : ℝ) + 1)).congr_deriv ?_
          simp only [id_eq, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one]
          rw [mul_comm, mul_div_assoc, div_self hk1, mul_one]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun x => (x - a) ^ k).intervalIntegrable a t)]
        simp only [sub_self, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero]
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (sub_nonneg.mpr hat)]
      · rw [intervalIntegral.integral_symm t a, abs_neg]
        have heq : Set.EqOn (fun u => |u - a| ^ k) (fun u => (a - u) ^ k) (Set.uIcc t a) := by
          intro u hu
          rw [Set.uIcc_of_le hta, Set.mem_Icc] at hu
          dsimp only
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)]
        rw [intervalIntegral.integral_congr heq]
        have hd : ∀ u ∈ Set.uIcc t a,
            HasDerivAt (fun x => -((a - x) ^ (k + 1) / (k + 1 : ℝ))) ((a - u) ^ k) u := by
          intro u _
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have h := ((hasDerivAt_const u a).sub (hasDerivAt_id u)).pow (k + 1)
          refine (h.div_const ((k : ℝ) + 1)).neg.congr_deriv ?_
          simp only [Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one, Nat.cast_add, Nat.cast_one,
            Nat.add_sub_cancel, neg_div, neg_neg]
          rw [mul_comm, mul_div_assoc, div_self hk1, mul_one]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun x => (a - x) ^ k).intervalIntegrable t a)]
        simp only [sub_self, zero_pow (Nat.succ_ne_zero k), zero_div, neg_zero, zero_sub, neg_neg]
        rw [abs_of_nonneg (by positivity), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hta)]
    rw [hpow]
    ring
  exact h1.trans_eq hint

private lemma taylor_quad_bound {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g)
    (m b M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ t ∈ Set.uIcc m b, |iteratedDeriv 3 g t| ≤ M) :
    |g b - quadraticTaylor g m b| ≤ M / 6 * |b - m| ^ 3 := by
  let φ : ℝ → ℝ := fun x => g x - quadraticTaylor g m x
  let φ' : ℝ → ℝ := fun x => deriv g x - (deriv g m + iteratedDeriv 2 g m * (x - m))
  let φ'' : ℝ → ℝ := fun x => iteratedDeriv 2 g x - iteratedDeriv 2 g m
  have hg1 : Differentiable ℝ g := hg.differentiable (by simp)
  have hg2 : Differentiable ℝ (deriv g) := by
    rw [← iteratedDeriv_one]
    exact hg.differentiable_iteratedDeriv 1 (WithTop.coe_lt_top _)
  have hg3 : Differentiable ℝ (iteratedDeriv 2 g) :=
    hg.differentiable_iteratedDeriv 2 (WithTop.coe_lt_top _)
  have hc3 : Continuous (iteratedDeriv 3 g) :=
    hg.continuous_iteratedDeriv 3 le_top
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (φ' x) x := by
    intro x
    have hq : HasDerivAt (quadraticTaylor g m) (deriv g m + iteratedDeriv 2 g m * (x - m)) x := by
      have h1 := ((hasDerivAt_const x (g m)).add
        ((hasDerivAt_const x (deriv g m)).mul ((hasDerivAt_id x).sub_const m))).add
        ((hasDerivAt_const x (iteratedDeriv 2 g m / 2)).mul
          (((hasDerivAt_id x).sub_const m).pow 2))
      exact h1.congr_deriv (by simp; ring)
    exact hg1.differentiableAt.hasDerivAt.sub hq
  have hφ'_deriv : ∀ x : ℝ, HasDerivAt φ' (φ'' x) x := by
    intro x
    have h2 : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
      have heq : iteratedDeriv 2 g x = deriv (deriv g) x := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      rw [heq]
      exact hg2.differentiableAt.hasDerivAt
    have hq' : HasDerivAt (fun y => deriv g m + iteratedDeriv 2 g m * (y - m))
        (iteratedDeriv 2 g m) x := by
      have h1 := (hasDerivAt_const x (deriv g m)).add
        ((hasDerivAt_const x (iteratedDeriv 2 g m)).mul ((hasDerivAt_id x).sub_const m))
      exact h1.congr_deriv (by simp)
    exact h2.sub hq'
  have hφ''_deriv : ∀ x : ℝ, HasDerivAt φ'' (iteratedDeriv 3 g x) x := by
    intro x
    have h3 : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g x) x := by
      have heq : iteratedDeriv 3 g x = deriv (iteratedDeriv 2 g) x := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
      rw [heq]
      exact hg3.differentiableAt.hasDerivAt
    exact (h3.sub (hasDerivAt_const x (iteratedDeriv 2 g m))).congr_deriv (sub_zero _)
  have hφ''_bd : ∀ u ∈ Set.uIcc m b, |φ'' u| ≤ M * |u - m| ^ 1 := by
    intro u hu
    have heq : φ'' u = ∫ v in m..u, iteratedDeriv 3 g v := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hφ''_deriv v)
        (hc3.intervalIntegrable m u)]
      simp [φ'']
    rw [heq]
    have hbd := abs_integral_sub_pow_le (k := 0) hM0 (hc3.intervalIntegrable m u) fun v hv => by
      simp only [pow_zero, mul_one]
      exact hM v (Set.uIcc_subset_uIcc_left hu hv)
    simpa using hbd
  have hφ'_bd : ∀ u ∈ Set.uIcc m b, |φ' u| ≤ M / 2 * |u - m| ^ 2 := by
    intro u hu
    have hc'' : Continuous φ'' := hg3.continuous.sub continuous_const
    have heq : φ' u = ∫ v in m..u, φ'' v := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hφ'_deriv v)
        (hc''.intervalIntegrable m u)]
      simp [φ']
    have hbd := abs_integral_sub_pow_le (k := 1) hM0 (hc''.intervalIntegrable m u) fun v hv =>
      hφ''_bd v (Set.uIcc_subset_uIcc_left hu hv)
    rw [← heq] at hbd
    exact hbd.trans_eq (by norm_num; ring)
  have hφ_eq : φ b = ∫ v in m..b, φ' v := by
    have hc' : Continuous φ' :=
      hg2.continuous.sub (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hφ_deriv v)
      (hc'.intervalIntegrable m b)]
    simp [φ, quadraticTaylor]
  have hc' : Continuous φ' :=
    hg2.continuous.sub (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  have hbd := abs_integral_sub_pow_le (k := 2) (by positivity : 0 ≤ M / 2)
    (hc'.intervalIntegrable m b) hφ'_bd
  rw [← hφ_eq] at hbd
  simpa [φ] using hbd.trans_eq (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_73015.main := by
  intro Ω _ μ _ X hX g hg M hM
  dsimp only
  set m : ℝ := ∫ z, X z ∂μ
  have hM0 : 0 ≤ M := by
    obtain ⟨ω₀, hω₀⟩ := hM.exists
    exact le_trans (abs_nonneg _) (hω₀ m Set.left_mem_uIcc)
  have hXm3 : MemLp (fun ω => X ω - m) 3 μ := hX.sub (memLp_const m)
  have hint3 : Integrable (fun ω => |X ω - m| ^ 3) μ := by
    have h := hXm3.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.norm_eq_abs] using h
  have hXm2 : MemLp (fun ω => X ω - m) 2 μ := hXm3.mono_exponent (by norm_num)
  have hint2 : Integrable (fun ω => (X ω - m) ^ 2) μ :=
    (hXm2.integrable_mul hXm2).congr (ae_of_all _ fun ω => (sq (X ω - m)).symm)
  have hXm1 : MemLp (fun ω => X ω - m) 1 μ := hXm3.mono_exponent (by norm_num)
  have hint1 : Integrable (fun ω => X ω - m) μ := memLp_one_iff_integrable.mp hXm1
  have hint_q : Integrable (fun ω => quadraticTaylor g m (X ω)) μ :=
    ((integrable_const (g m)).add (hint1.const_mul _)).add (hint2.const_mul _)
  have hbound_ae : ∀ᵐ ω ∂μ, |g (X ω) - quadraticTaylor g m (X ω)| ≤ M / 6 * |X ω - m| ^ 3 :=
    hM.mono fun ω h => taylor_quad_bound hg m (X ω) M hM0 h
  have hint_diff : Integrable (fun ω => g (X ω) - quadraticTaylor g m (X ω)) μ := by
    refine (hint3.const_mul (M / 6)).mono' ?_ ?_
    · exact (hg.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable).sub
        hint_q.aestronglyMeasurable
    · refine hbound_ae.mono fun ω h => ?_
      simpa [Real.norm_eq_abs] using h
  have hint_g : Integrable (fun ω => g (X ω)) μ :=
    (hint_diff.add hint_q).congr (ae_of_all _ fun ω => by simp)
  calc |(∫ ω, g (X ω) ∂μ) - (∫ ω, quadraticTaylor g m (X ω) ∂μ)|
      = |∫ ω, (g (X ω) - quadraticTaylor g m (X ω)) ∂μ| := by
        rw [integral_sub hint_g hint_q]
    _ ≤ ∫ ω, |g (X ω) - quadraticTaylor g m (X ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (M / 6 * |X ω - m| ^ 3) ∂μ :=
        integral_mono_ae hint_diff.abs (hint3.const_mul (M / 6)) hbound_ae
    _ = M / 6 * ∫ ω, |X ω - m| ^ 3 ∂μ := integral_const_mul _ _
