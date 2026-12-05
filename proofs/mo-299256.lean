import OMAStatements.S_mo_299256

open OMA.S_mo_299256
open Filter Set MeasureTheory

namespace OMA.BesselSquare

noncomputable def coeff (n : ℕ) : ℝ :=
  (-1 : ℝ)^n / (4^(n+1) * (n.factorial : ℝ) * ((n+2).factorial : ℝ))

abbrev ex (n : ℕ) : ℕ := 2*n+2

lemma bessel_series (x : ℝ) : besselJ 2 x = ∑' n : ℕ, coeff n * x^(ex n) := by
  unfold besselJ
  norm_num
  congr 1
  funext n
  simp only [coeff, ex, div_pow, pow_add, pow_mul]
  ring

lemma coeff_rec (n : ℕ) :
    coeff (n+1) * (4*((n:ℝ)+1)*((n:ℝ)+3)) = -coeff n := by
  unfold coeff
  have h : n + 1 + 2 = (n+2)+1 := by omega
  rw [h, Nat.factorial_succ (n+2), Nat.factorial_succ n]
  push_cast
  simp only [pow_succ (-1 : ℝ), pow_succ (4 : ℝ)]
  have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n+2).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma coeff_abs_rec (n : ℕ) :
    |coeff (n+1)| * (4*((n:ℝ)+1)*((n:ℝ)+3)) = |coeff n| := by
  have h := congrArg abs (coeff_rec n)
  simpa only [abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ 4*((n:ℝ)+1)*((n:ℝ)+3) by positivity)] using h

lemma summable_bound (R : ℝ) (hR : 0 ≤ R) : Summable (fun n : ℕ => |coeff n| * R^n) := by
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hp : R ≤ (1/2 : ℝ) * (4*((n:ℝ)+1)*((n:ℝ)+3)) := by
    nlinarith [show (0:ℝ) ≤ n by positivity, sq_nonneg (n:ℝ)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ |coeff (n+1)| * R^(n+1) by positivity), abs_of_nonneg (show 0 ≤ |coeff n| * R^n by positivity), pow_succ]
  calc
    |coeff (n+1)| * (R^n * R) ≤ |coeff (n+1)| * (R^n * ((1/2) * (4*((n:ℝ)+1)*((n:ℝ)+3)))) := by gcongr
    _ = (1/2) * (|coeff n| * R^n) := by rw [← coeff_abs_rec n]; ring

lemma ex_bound (n : ℕ) : (ex n : ℝ) ≤ 2 * (2 : ℝ)^n := by
  induction n with
  | zero => norm_num [ex]
  | succ n ih =>
    simp only [ex, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at *
    rw [pow_succ]
    have h : (1:ℝ) ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    calc
      _ ≤ 2 * (2:ℝ)^n + 2 := by linarith only [ih]
      _ ≤ _ := by linarith only [h]

lemma mono_summable (j l : ℕ) (hl : l ≤ 2) (x : ℝ) :
    Summable (fun n : ℕ => coeff n * (ex n : ℝ)^l * x^(2*n+j)) := by
  have h := (summable_bound (4 * |x|^2) (by positivity)).mul_left (4 * |x|^j)
  refine h.of_norm_bounded (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (show 0 ≤ (ex n : ℝ) by positivity), pow_add, pow_mul, mul_pow]
  have h1 : (ex n : ℝ)^l ≤ (ex n : ℝ)^2 := by
    apply pow_le_pow_right₀ _ hl
    simp only [ex, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith [show (0:ℝ) ≤ n by positivity]
  have h2 : (ex n : ℝ)^2 ≤ 4 * (4:ℝ)^n := by
    calc
      _ ≤ (2 * (2:ℝ)^n)^2 := by gcongr; exact ex_bound n
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm n, pow_mul]; norm_num
  calc
    |coeff n| * (ex n : ℝ)^l * ((|x| ^ 2) ^ n * |x| ^ j)
        ≤ |coeff n| * (4 * (4:ℝ)^n) * ((|x| ^ 2) ^ n * |x| ^ j) := by gcongr; exact h1.trans h2
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
lemma mono_deriv (l : ℕ) (hl : l ≤ 1) (x : ℝ) :
    HasDerivAt (fun z : ℝ => ∑' n : ℕ, coeff n * (ex n : ℝ)^l * z^(ex n))
      (∑' n : ℕ, coeff n * (ex n : ℝ)^(l+1) * x^(2*n+1)) x := by
  let M := |x| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hs : Summable (fun n : ℕ => |coeff n| * (ex n : ℝ)^(l+1) * M^(2*n+1)) := by
    have h := (mono_summable 1 (l+1) (by omega) M).abs
    simpa only [abs_mul, abs_pow, abs_of_nonneg hM.le, Nat.abs_cast] using h
  have h0 : (0:ℝ) ∈ Ioo (-M) M := ⟨by linarith, hM⟩
  have hx : x ∈ Ioo (-M) M := abs_lt.mp (show |x| < M by dsimp [M]; linarith)
  have hsum : Summable (fun n : ℕ => coeff n * (ex n : ℝ)^l * (0:ℝ)^(ex n)) := mono_summable 2 l (by omega) 0
  have hterm (n : ℕ) (z : ℝ) : HasDerivAt (fun z : ℝ => coeff n * (ex n : ℝ)^l * z^(ex n))
      (coeff n * (ex n : ℝ)^(l+1) * z^(2*n+1)) z := by
    have he : coeff n * (ex n : ℝ)^(l+1) * z^(2*n+1) =
        coeff n * (ex n : ℝ)^l * ((ex n : ℝ) * z^(ex n-1) * 1) := by
      rw [show ex n - 1 = 2*n+1 by rfl, pow_succ]
      ring
    rw [he]
    exact ((hasDerivAt_id z).pow (ex n)).const_mul (coeff n * (ex n : ℝ)^l)
  have hbound (n : ℕ) (z : ℝ) (hz : z ∈ Ioo (-M) M) :
      ‖coeff n * (ex n : ℝ)^(l+1) * z^(2*n+1)‖ ≤ |coeff n| * (ex n : ℝ)^(l+1) * M^(2*n+1) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
    gcongr
    exact (abs_lt.mpr hz).le
  exact hasDerivAt_tsum_of_isPreconnected (t := Ioo (-M) M) (y₀ := 0) hs isOpen_Ioo
    (convex_Ioo _ _).isPreconnected (fun n z _ => hterm n z) hbound h0 hsum hx

noncomputable def d (x : ℝ) : ℝ := ∑' n : ℕ, coeff n * (ex n : ℝ) * x^(2*n+1)
noncomputable def p (x : ℝ) : ℝ := ∑' n : ℕ, coeff n * (ex n : ℝ) * x^(ex n)
noncomputable def dp (x : ℝ) : ℝ := ∑' n : ℕ, coeff n * (ex n : ℝ)^2 * x^(2*n+1)

lemma hd (x : ℝ) : HasDerivAt (besselJ 2) (d x) x := by
  have h : besselJ 2 = fun z : ℝ => ∑' n : ℕ, coeff n * z^(ex n) := funext bessel_series
  rw [h]
  simpa only [pow_zero, mul_one, pow_one, d, Nat.zero_add] using mono_deriv 0 (by omega) x

lemma hp (x : ℝ) : HasDerivAt p (dp x) x := by
  change HasDerivAt (fun z : ℝ => ∑' n : ℕ, coeff n * (ex n : ℝ) * z^(ex n)) (dp x) x
  simpa only [dp, pow_one, show (1:ℕ)+1 = 2 from rfl] using mono_deriv 1 (by omega) x

lemma p_eq (x : ℝ) : p x = x * d x := by
  rw [p, d, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [show ex n = (2*n+1)+1 by rfl, pow_succ]
  ring

lemma dp_eq (x : ℝ) : x * dp x = (4-x^2) * besselJ 2 x := by
  have hs0 : Summable (fun n : ℕ => coeff n * x^(ex n)) := by
    simpa only [pow_zero, mul_one] using mono_summable 2 0 (by omega) x
  have hs2 := mono_summable 2 2 (by omega) x
  have hdif : x * dp x - 4 * besselJ 2 x =
      ∑' n : ℕ, coeff n * ((ex n : ℝ)^2 - 4) * x^(ex n) := by
    have hh : x * dp x = ∑' n : ℕ, coeff n * (ex n : ℝ)^2 * x^(ex n) := by
      rw [dp, ← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [show ex n = (2*n+1)+1 by rfl, pow_succ]
      ring
    rw [hh, bessel_series, ← tsum_mul_left, ← hs2.tsum_sub (hs0.mul_left 4)]
    apply tsum_congr
    intro n
    ring
  have hs : Summable (fun n : ℕ => coeff n * ((ex n : ℝ)^2 - 4) * x^(ex n)) := by
    refine (hs2.sub (hs0.mul_left 4)).congr fun n => ?_
    ring
  rw [hs.tsum_eq_zero_add] at hdif
  have hh' : (∑' n : ℕ, coeff (n+1) * ((ex (n+1) : ℝ)^2 - 4) * x^(ex (n+1))) = -x^2 * besselJ 2 x := by
    rw [bessel_series, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [show (ex (n+1) : ℝ)^2 - 4 = 4*((n:ℝ)+1)*((n:ℝ)+3) by push_cast [ex]; ring, coeff_rec]
    rw [show ex (n+1) = ex n + 2 by dsimp [ex]; omega, pow_add]
    ring
  rw [hh'] at hdif
  norm_num [ex] at hdif
  linear_combination hdif

noncomputable def weight (r : ℝ) : ℝ := r - 6*r^3 - 5*r^5 + 14*r^7

set_option maxHeartbeats 1000000 in
lemma orthogonal (L : ℝ) (hL : L ≠ 0) (y p dy dp : ℝ → ℝ)
    (hy : ∀ r, HasDerivAt y (dy r) r) (hp : ∀ r, HasDerivAt p (dp r) r)
    (hy' : ∀ r, r * dy r = p r) (hp' : ∀ r, r * dp r = (4-L*r^2)*y r)
    (hy0 : y 0 = 0) (hp0 : p 0 = 0) (hp1 : p 1 = 0) :
    (∫ r in (0:ℝ)..1, y r ^ 2 * weight r) = 0 := by
  let A (r : ℝ) := L - 12 - 2*L*r^2 + (-L-12)*r^4 + 2*L*r^6
  let B (r : ℝ) := 4*L*r^2 + (4*L+48)*r^4 - 12*L*r^6
  let C (r : ℝ) := -4*L*r^2 + (-8*L-96)*r^4 + 36*L*r^6
  let E (r : ℝ) := p r ^ 2 + (L*r^2-4)*y r^2
  let F (r : ℝ) := A r * E r + B r * (y r * p r) + C r * y r^2
  have hF : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt F ((2*L^2) * (y r^2 * weight r)) r := by
    intro r hr
    have hn : r ≠ 0 := ne_of_gt hr.1
    have hd1 : dy r = p r / r := by rw [eq_div_iff hn, mul_comm, hy']
    have hd2 : dp r = (4-L*r^2)*y r / r := by rw [eq_div_iff hn, mul_comm (dp r), hp']
    have h2 := (hasDerivAt_id r).pow 2
    have h4 := (hasDerivAt_id r).pow 4
    have h6 := (hasDerivAt_id r).pow 6
    have hA := (((h2.const_mul (2*L)).const_sub (L-12)).add (h4.const_mul (-L-12))).add (h6.const_mul (2*L))
    have hB := ((h2.const_mul (4*L)).add (h4.const_mul (4*L+48))).sub (h6.const_mul (12*L))
    have hC := ((h2.const_mul (-4*L)).add (h4.const_mul (-8*L-96))).add (h6.const_mul (36*L))
    have hE := ((hp r).pow 2).add (((h2.const_mul L).sub_const 4).mul ((hy r).pow 2))
    convert ((hA.mul hE).add (hB.mul ((hy r).mul (hp r)))).add (hC.mul ((hy r).pow 2)) using 1 <;> try rfl
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id_eq, weight]
    rw [hd1, hd2]
    norm_num
    field_simp
    ring
  have hcy : Continuous y := continuous_iff_continuousAt.mpr (fun r => (hy r).continuousAt)
  have hcp : Continuous p := continuous_iff_continuousAt.mpr (fun r => (hp r).continuousAt)
  have hcF : Continuous F := by dsimp [F, A, B, C, E]; fun_prop
  have hcg : Continuous (fun r => (2*L^2) * (y r^2 * weight r)) := by unfold weight; fun_prop
  have h0 : F 0 = 0 := by simp [F, E, hy0, hp0]
  have h1 : F 1 = 0 := by simp [F, A, B, C, E, hp1]; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by norm_num : (0:ℝ) ≤ 1)
    hcF.continuousOn (fun r hr => (hF r hr).hasDerivWithinAt) (hcg.intervalIntegrable 0 1)
  rw [h1, h0, sub_zero, intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity : (2:ℝ)*L^2 ≠ 0)

lemma bessel_orthogonal (t : ℝ) (ht : 0 < t) (hdt : HasDerivAt (besselJ 2) 0 t) :
    (∫ r in (0:ℝ)..1, besselJ 2 (t*r)^2 * weight r) = 0 := by
  have hz (n : ℕ) : (0:ℝ)^ex n = 0 := zero_pow (by dsimp [ex]; omega)
  refine orthogonal (t^2) (by positivity) (fun r => besselJ 2 (t*r)) (fun r => p (t*r))
    (fun r => d (t*r)*t) (fun r => dp (t*r)*t) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro r
    simpa only [id_eq, mul_one, Function.comp_def] using (hd (t*r)).comp r ((hasDerivAt_id r).const_mul t)
  · intro r
    simpa only [id_eq, mul_one, Function.comp_def] using (hp (t*r)).comp r ((hasDerivAt_id r).const_mul t)
  · intro r
    rw [p_eq]
    ring
  · intro r
    calc
      r * (dp (t*r)*t) = (t*r)*dp (t*r) := by ring
      _ = _ := by rw [dp_eq]; ring
  · simp only [mul_zero, bessel_series, hz, tsum_zero]
  · simp [p_eq]
  · have h := (hd t).unique hdt
    simp [p_eq, h]

end OMA.BesselSquare

open OMA.BesselSquare

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299256.main) := by
  intro H
  let g : C(Icc (0:ℝ) 1, ℝ) := ⟨fun r => weight r, by unfold weight; fun_prop⟩
  have hg := H 2 g (fun t ht hd => ?_) (by norm_num)
  · have hf := congrArg (fun f : C(Icc (0:ℝ) 1, ℝ) => f ⟨1, by norm_num⟩) hg
    change weight 1 = 0 at hf
    norm_num [weight] at hf
  · refine Eq.trans (intervalIntegral.integral_congr (fun r hr => ?_)) (bessel_orthogonal t ht hd)
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
    rw [IccExtend_of_mem _ _ hr]
    rfl
