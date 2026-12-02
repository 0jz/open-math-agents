import OMAStatements.S_mo_160324
import Mathlib.Analysis.Fourier.Convolution

open MeasureTheory Set Finset Convolution FourierTransform Complex Filter
open scoped FourierTransform BigOperators
namespace OMA.S_mo_160324

noncomputable def phase (a x : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * x * a) * Complex.I)
lemma phase_norm (a x : ℝ) : ‖phase a x‖ = 1 := by rw [phase, Complex.norm_exp]; simp
lemma phase_add (a b x : ℝ) : phase (a+b) x = phase a x * phase b x := by
  have H : 2 * Real.pi * x * (a+b) = 2 * Real.pi * x * a + 2 * Real.pi * x * b := by ring
  simp only [phase, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, H]
lemma phase_conj (a x : ℝ) : (starRingEnd ℂ) (phase a x) = phase (-a) x := by
  have H : -(2 * Real.pi * x * a) = 2 * Real.pi * x * (-a) := by ring
  rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    ← neg_mul, ← Complex.ofReal_neg, H]
lemma phase_nat (a x : ℝ) (n : ℕ) : phase (a * n) x = phase a x ^ n := by
  induction n with
  | zero => simp [phase]
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, phase_add, ih, pow_succ]

noncomputable def rad (z : ℂ) : ℂ := z * (‖z‖ : ℂ)
lemma rad_mul (z w : ℂ) : rad (z*w) = rad z * rad w := by
  simp only [rad, norm_mul, Complex.ofReal_mul]
  ring
lemma rad_real (r : ℝ) (hr : 0 ≤ r) : rad (r : ℂ) = (↑(r^2) : ℂ) := by
  simp [rad, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, pow_two]

-- The square of z(128 + 16z - z²) and its image under rad on the unit circle.
noncomputable def pp : Fin 9 → ℝ := ![0,0,16384,4096,0,-32,1,0,0]
noncomputable def qq : Fin 9 → ℝ := ![-2097152,32768000,280969216,101457920,6160768,-1054768,-48383,6128,-128]
lemma pp_calc (z : ℂ) : (∑ j : Fin 9, (pp j : ℂ) * z ^ j.val) = (z * (128+16*z-z^2))^2 := by
  simp [Fin.sum_univ_succ, pp]
  ring
lemma qq_calc (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ j : Fin 9, (qq j : ℂ) * z ^ j.val) = (z * (128+16*z-z^2))^2 * (↑(‖z * (128+16*z-z^2)‖ ^ 2) : ℂ) := by
  let w := (starRingEnd ℂ) z
  have hw : z * w = 1 := by
    dsimp [w]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rw [map_mul, map_sub, map_add, map_mul, map_pow]
  simp only [map_ofNat]
  change _ = (z * (128+16*z-z^2))^2 * (z * (128+16*z-z^2) * (w * (128+16*w-w^2)))
  calc
    _ = (128+16*z-z^2)^3 * (128*z^2+16*z-1) := by
      simp [Fin.sum_univ_succ, qq]
      ring
    _ = (128+16*z-z^2)^3 * (128*z^2+16*z*(z*w)-(z*w)^2) := by simp [hw]
    _ = (128+16*z-z^2)^3 * (128*z^2+16*z*(z*w)-(z*w)^2) * (z*w) := by simp [hw]
    _ = _ := by ring
lemma pp_mass : (∑ j, |pp j|) = 20513 := by norm_num [Fin.sum_univ_succ, pp]
lemma qq_mass : (∑ j, |qq j|) = 424562463 := by norm_num [Fin.sum_univ_succ, qq]

noncomputable def poly (c : Fin 9 → ℝ) (a x : ℝ) : ℂ := ∑ j : Fin 9, (c j : ℂ) * phase (a * j.val) x
lemma rad_poly (a x : ℝ) : rad (poly pp a x) = poly qq a x := by
  simp only [poly, phase_nat, pp_calc, qq_calc _ (phase_norm a x), rad, norm_pow]

-- Independent coefficients of the products are indexed by base-nine digits.
def Ix : ℕ → Type
  | 0 => Unit
  | n+1 => Fin 9 × Ix n
instance ixFT (n : ℕ) : Fintype (Ix n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI : Fintype (Ix n) := ih
    exact inferInstanceAs (Fintype (Fin 9 × Ix n))
def digit : (n : ℕ) → Ix n → ℕ
  | 0, _ => 0
  | n+1, j => j.1.val + 9 * digit n j.2
lemma digit_inj (n : ℕ) : Function.Injective (digit n) := by
  induction n with
  | zero => intro i j _; exact Subsingleton.elim (α := Unit) i j
  | succ n ih =>
    intro i j h
    change i.1.val + 9 * digit n i.2 = j.1.val + 9 * digit n j.2 at h
    have hi := i.1.isLt
    have hj := j.1.isLt
    exact Prod.ext (Fin.ext (by omega)) (ih (by omega))
noncomputable def coef (c : Fin 9 → ℝ) : (n : ℕ) → Ix n → ℝ
  | 0, _ => 1
  | n+1, j => c j.1 * coef c n j.2
noncomputable def expr (c : Fin 9 → ℝ) : ℕ → ℝ → ℝ → ℂ
  | 0, _, _ => 1
  | n+1, a, x => poly c a x * expr c n (9*a) x
lemma rad_expr (n : ℕ) (a x : ℝ) : rad (expr pp n a x) = expr qq n a x := by
  induction n generalizing a with
  | zero => simp [expr, rad]
  | succ n ih => rw [expr, expr, rad_mul, rad_poly, ih]
lemma expr_sum (c : Fin 9 → ℝ) (n : ℕ) (a x : ℝ) :
    expr c n a x = ∑ j : Ix n, (coef c n j : ℂ) * phase (a * digit n j) x := by
  induction n generalizing a with
  | zero =>
    change _ = ∑ j : Unit, (coef c 0 j : ℂ) * phase (a * digit 0 j) x
    simp [expr, digit, coef, phase]
  | succ n ih =>
    rw [expr, ih, poly, sum_mul]
    change _ = ∑ j : Fin 9 × Ix n, _
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [coef, Complex.ofReal_mul, digit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [mul_add, phase_add]
    have H : a * (9 * (digit n k : ℝ)) = 9 * a * (digit n k : ℝ) := by ring
    rw [H]
    ring
lemma coef_mass (c : Fin 9 → ℝ) (n : ℕ) :
    (∑ j : Ix n, |coef c n j|) = (∑ j : Fin 9, |c j|)^n := by
  induction n with
  | zero => simp [coef]; rfl
  | succ n ih =>
    change (∑ j : Fin 9 × Ix n, |c j.1 * coef c n j.2|) = _
    simp_rw [Fintype.sum_prod_type, abs_mul, ← mul_sum, ih, ← sum_mul, pow_succ']

noncomputable def invS (b : SchwartzMap ℝ ℂ) : ℝ → ℂ := ⇑(𝓕⁻ b : SchwartzMap ℝ ℂ)
lemma invS_fourier (b : SchwartzMap ℝ ℂ) : 𝓕 (invS b) = (b : ℝ → ℂ) := by
  rw [invS, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
lemma fourier_zero_fn : (𝓕 (0 : ℝ → ℂ) : ℝ → ℂ) = 0 := by
  funext x
  rw [Real.fourier_eq]
  simp
lemma A_inv (b : SchwartzMap ℝ ℂ) : invS b ∈ A :=
  ⟨(𝓕⁻ b : SchwartzMap ℝ ℂ).continuous, (𝓕⁻ b : SchwartzMap ℝ ℂ).integrable,
    by rw [invS_fourier]; exact b.integrable⟩
lemma inv_integral (b : SchwartzMap ℝ ℂ) (x : ℝ) : invS b x = ∫ t : ℝ, phase t x * b t := by
  rw [invS, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [phase, Real.inner_apply, smul_eq_mul]
  have H : 2 * Real.pi * (t*x) = 2 * Real.pi * x * t := by ring
  rw [H]

-- A real nonnegative spatial envelope, with Fourier support of radius two.
noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
noncomputable def base : SchwartzMap ℝ ℂ :=
  (bump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)
lemma base_apply (x : ℝ) : base x = (bump x : ℂ) := rfl
lemma base_supp (x : ℝ) (hx : 1 ≤ |x|) : base x = 0 := by
  rw [base_apply, bump.zero_of_le_dist, Complex.ofReal_zero]
  simpa [bump, Real.dist_eq] using hx
lemma base_inv_real (x : ℝ) : (starRingEnd ℂ) (invS base x) = invS base x := by
  rw [inv_integral]
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearEquiv.toContinuousLinearMap
  let F : ℝ → ℂ := fun v => phase v x * base v
  have hcont : Continuous F := by
    dsimp [F, phase]
    exact (by fun_prop : Continuous fun v : ℝ => cexp (↑(2 * Real.pi * x * v) * I)).mul base.continuous
  have hF : Integrable F volume := by
    apply base.integrable.norm.mono' hcont.aestronglyMeasurable
    filter_upwards [] with v
    simp [F, phase_norm]
  change L (∫ v, F v) = ∫ v, F v
  rw [← L.integral_comp_comm hF]
  calc
    _ = ∫ v : ℝ, F (-v) := by
      apply integral_congr_ae
      filter_upwards [] with v
      change (starRingEnd ℂ) (F v) = F (-v)
      simp only [F, map_mul, phase_conj, base_apply, Complex.conj_ofReal, bump.neg]
    _ = _ := integral_neg_eq_self F volume
noncomputable def cv (b c : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) b c
lemma cv_apply (b c : SchwartzMap ℝ ℂ) (x : ℝ) :
    cv b c x = ∫ t : ℝ, b t * c (x-t) := by
  rw [cv, SchwartzMap.convolution_apply]
  rfl
lemma cv_supp {b c : SchwartzMap ℝ ℂ} {r s x : ℝ}
    (hb : ∀ t, r ≤ |t| → b t = 0) (hc : ∀ t, s ≤ |t| → c t = 0)
    (hx : r+s ≤ |x|) : cv b c x = 0 := by
  rw [cv_apply]
  have h : ∀ t : ℝ, b t * c (x-t) = 0 := by
    intro t
    by_cases ht : r ≤ |t|
    · rw [hb t ht, zero_mul]
    · have hi : |x| ≤ |t| + |x-t| := by
        calc
          |x| = |t+(x-t)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      rw [hc (x-t) (by linarith), mul_zero]
  simp [h]
lemma inv_cv (b c : SchwartzMap ℝ ℂ) (x : ℝ) :
    invS (cv b c) x = invS b x * invS c x := by
  simp only [invS, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe,
    cv, SchwartzMap.fourier_convolution_apply]
  exact Real.fourier_mul_convolution_eq b.integrable c.integrable (-x)
lemma envelope_rad (x : ℝ) : rad (invS (cv base base) x) = invS (cv (cv base base) (cv base base)) x := by
  have h : invS (cv base base) x = (↑(‖invS base x‖^2) : ℂ) := by
    rw [inv_cv, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, base_inv_real]
  rw [inv_cv (cv base base) (cv base base), h, rad_real _ (sq_nonneg _), Complex.ofReal_pow, pow_two]
lemma mass_pos (b : SchwartzMap ℝ ℂ) (hb : ∃ x, b x ≠ 0) : 0 < ∫ x : ℝ, ‖b x‖ := by
  obtain ⟨x,hx⟩ := hb
  exact integral_pos_of_integrable_nonneg_nonzero b.continuous.norm b.integrable.norm (fun _ => norm_nonneg _) (by simpa using hx)
lemma cv_exists (b : SchwartzMap ℝ ℂ) (hb : ∃ x, b x ≠ 0) : ∃ x, cv b b x ≠ 0 := by
  have hi : ∃ x, invS b x ≠ 0 := by
    by_contra! h
    have h' : invS b = 0 := funext h
    obtain ⟨x,hx⟩ := hb
    exact hx (congrFun ((invS_fourier b).symm.trans (by rw [h', fourier_zero_fn])) x)
  obtain ⟨x,hx⟩ := hi
  by_contra! h
  have hh : cv b b = 0 := by ext x; exact h x
  have ht := inv_cv b b x
  rw [hh, invS, fourierInv_zero, zero_apply] at ht
  exact (mul_ne_zero hx hx) ht.symm

noncomputable def shifted (b : SchwartzMap ℝ ℂ) (a : ℝ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compSubConstCLM ℂ a b
lemma shifted_apply (b : SchwartzMap ℝ ℂ) (a x : ℝ) : shifted b a x = b (x-a) := rfl
lemma inv_shifted (b : SchwartzMap ℝ ℂ) (a x : ℝ) : invS (shifted b a) x = phase a x * invS b x := by
  rw [inv_integral, inv_integral, ← integral_const_mul]
  have H := integral_add_right_eq_self (μ := volume) (fun t : ℝ => phase t x * shifted b a t) a
  rw [← H]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [shifted_apply, add_sub_cancel_right, add_comm t a, phase_add, mul_assoc]
noncomputable def packed {ι : Type} [Fintype ι] (b : SchwartzMap ℝ ℂ) (a c : ι → ℝ) : SchwartzMap ℝ ℂ :=
  ∑ i, (c i : ℂ) • shifted b (a i)
lemma packed_apply {ι : Type} [Fintype ι] (b : SchwartzMap ℝ ℂ) (a c : ι → ℝ) (x : ℝ) :
    packed b a c x = ∑ i, (c i : ℂ) * b (x-a i) := by
  simp [packed, shifted_apply]
lemma inv_packed {ι : Type} [Fintype ι] (b : SchwartzMap ℝ ℂ) (a c : ι → ℝ) (x : ℝ) :
    invS (packed b a c) x = invS b x * ∑ i, (c i : ℂ) * phase (a i) x := by
  let L : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ := fourierInvCLM ℂ _
  change (L (packed b a c)) x = _
  simp only [packed, map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change _ * invS (shifted b (a i)) x = _
  rw [inv_shifted]
  ring
lemma norm_packed {ι : Type} [Fintype ι] (b : SchwartzMap ℝ ℂ) (a c : ι → ℝ)
    (h : ∀ x i j, i ≠ j → b (x-a i) = 0 ∨ b (x-a j) = 0) :
    (∫ x : ℝ, ‖packed b a c x‖) = (∑ i, |c i|) * ∫ x : ℝ, ‖b x‖ := by
  classical
  have he (x : ℝ) : ‖packed b a c x‖ = ∑ i, ‖(c i : ℂ) * b (x-a i)‖ := by
    rw [packed_apply]
    by_cases hh : ∃ i, b (x-a i) ≠ 0
    · obtain ⟨i, hi⟩ := hh
      have hz : ∀ j, j ≠ i → b (x-a j) = 0 := fun j hj => (h x j i hj).resolve_right hi
      rw [sum_eq_single i, sum_eq_single i]
      all_goals simp_all
    · push Not at hh
      simp [hh]
  simp_rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_sub_right_eq_self (f := fun x : ℝ => ‖b x‖)]
  · intro i _
    exact ((shifted b (a i)).integrable.norm).const_mul _
lemma support_separated {ι : Type} (b : SchwartzMap ℝ ℂ) (idx : ι → ℕ) (hi : Function.Injective idx)
    {r : ℝ} (hr : r ≤ 4) (hb : ∀ t, r ≤ |t| → b t = 0) :
    ∀ x i j, i ≠ j → b (x-10*(idx i : ℝ)) = 0 ∨ b (x-10*(idx j : ℝ)) = 0 := by
  intro x i j hij
  by_cases h₁ : r ≤ |x-10*(idx i : ℝ)|
  · exact Or.inl (hb _ h₁)
  by_cases h₂ : r ≤ |x-10*(idx j : ℝ)|
  · exact Or.inr (hb _ h₂)
  have h₁' := abs_lt.mp (lt_of_not_ge h₁)
  have h₂' := abs_lt.mp (lt_of_not_ge h₂)
  rcases lt_or_gt_of_ne (hi.ne hij) with hh | hh
  · have hR : (idx i : ℝ) + 1 ≤ idx j := by exact_mod_cast Nat.succ_le_of_lt hh
    exfalso; linarith [h₁'.2, h₂'.1]
  · have hR : (idx j : ℝ) + 1 ≤ idx i := by exact_mod_cast Nat.succ_le_of_lt hh
    exfalso; linarith [h₂'.2, h₁'.1]

noncomputable def packet (b : SchwartzMap ℝ ℂ) (c : Fin 9 → ℝ) (n : ℕ) (r : ℝ) : SchwartzMap ℝ ℂ :=
  packed b (fun j : Ix n => 10 * digit n j) (fun j => r * coef c n j)
lemma inv_packet (b : SchwartzMap ℝ ℂ) (c : Fin 9 → ℝ) (n : ℕ) (r x : ℝ) :
    invS (packet b c n r) x = (r : ℂ) * (invS b x * expr c n 10 x) := by
  rw [packet, inv_packed, expr_sum]
  simp only [Complex.ofReal_mul, mul_assoc, ← mul_sum]
  ring
lemma norm_packet (b : SchwartzMap ℝ ℂ) (c : Fin 9 → ℝ) (n : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ t : ℝ, 4 ≤ |t| → b t = 0) :
    fourierNorm (invS (packet b c n r)) = r * ((∑ j, |c j|)^n * ∫ x : ℝ, ‖b x‖) := by
  rw [fourierNorm, invS_fourier, packet, norm_packed _ _ _ (support_separated b (digit n) (digit_inj n) le_rfl hb)]
  simp_rw [abs_mul, abs_of_nonneg hr, ← mul_sum, coef_mass, mul_assoc]
lemma grow (M C m d : ℝ) (hM : 0 < M) (hm : 0 < m) (hd : 0 < d) :
    ∃ n : ℕ, C * M < (M / (m * 20513^n))^2 * (424562463^n * d) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 424562463/20513^2 by norm_num)
  obtain ⟨n, hn⟩ := (eventually_atTop.1 ((tendsto_atTop.1 ht) (C*m^2/(M*d)+1)))
  have hh : C*m^2/(M*d) < (424562463/(20513:ℝ)^2)^n := by
    have hn' : C*m^2/(M*d)+1 ≤ (424562463/(20513:ℝ)^2)^n := hn n le_rfl
    linarith
  have he : (M / (m * 20513^n))^2 * (424562463^n * d) =
      (M^2*d/m^2) * (424562463/20513^2)^n := by
    rw [div_pow, div_pow, mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
    field_simp
  have H : (C*m^2/(M*d)) * (M^2*d/m^2) = C*M := by field_simp
  refine ⟨n, ?_⟩
  rw [he, mul_comm (M^2*d/m^2), ← H]
  exact mul_lt_mul_of_pos_right hh (by positivity)

end OMA.S_mo_160324

open OMA.S_mo_160324 in
theorem OMA.solution : type_of% @OMA.S_mo_160324.main := by
  intro M hM C
  let b := cv base base
  let d := cv b b
  have hbase : ∃ x, base x ≠ 0 := by
    use 0
    rw [base_apply, bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)]
    norm_num
  have hb := cv_exists base hbase
  have hd := cv_exists b hb
  let m := ∫ x : ℝ, ‖b x‖
  let k := ∫ x : ℝ, ‖d x‖
  have hm : 0 < m := mass_pos b hb
  have hk : 0 < k := mass_pos d hd
  obtain ⟨n, hn⟩ := grow M C m k hM hm hk
  let r := M / (m * (20513:ℝ)^n)
  have hr : 0 < r := by dsimp [r]; positivity
  let f := invS (packet b pp n r)
  let F := invS (packet d qq n (r^2))
  have hF : mulAbs f = F := by
    funext x
    change rad (invS (packet b pp n r) x) = invS (packet d qq n (r^2)) x
    rw [inv_packet, inv_packet, rad_mul, rad_mul, rad_real _ hr.le, rad_expr]
    rw [show rad (invS b x) = invS d x from envelope_rad x]
  have hbs (t : ℝ) (ht : 2 ≤ |t|) : b t = 0 :=
    cv_supp base_supp base_supp (by linarith)
  have hds (t : ℝ) (ht : 4 ≤ |t|) : d t = 0 :=
    cv_supp hbs hbs (by linarith)
  have hfN : fourierNorm f = M := by
    change fourierNorm (invS (packet b pp n r)) = M
    rw [norm_packet b pp n r hr.le (fun t ht => hbs t (by linarith)), pp_mass]
    change (M / (m * 20513^n)) * (20513^n * m) = M
    rw [mul_comm (20513^n : ℝ) m, div_mul_cancel₀ _ (by positivity)]
  have hFN : fourierNorm F = r^2 * (424562463^n * k) := by
    exact (norm_packet d qq n (r^2) (sq_nonneg _) hds).trans (by rw [qq_mass])
  have hzA : (0 : ℝ → ℂ) ∈ A := by simpa [invS] using A_inv (0 : SchwartzMap ℝ ℂ)
  have hz : mulAbs (0 : ℝ → ℂ) = 0 := by funext x; simp [mulAbs]
  have hzN : fourierNorm (0 : ℝ → ℂ) = 0 := by rw [fourierNorm, fourier_zero_fn]; simp
  refine ⟨f, 0, ⟨A_inv _, by rw [hF]; exact A_inv _, hfN.le⟩,
    ⟨hzA, by rw [hz]; exact hzA, hzN.trans_le hM.le⟩, ?_⟩
  rw [sub_zero, hz, sub_zero, hfN, hF, hFN]
  exact hn