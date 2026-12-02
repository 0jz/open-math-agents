import OMAStatements.S_arxiv_2109_13835

open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace OMA.JetProof
open OMA.S_arxiv_2109_13835

lemma primitive_deriv {f : ℝ → ℝ} (hc : Continuous f) (s t : ℝ) :
    HasDerivAt (fun u => ∫ y in s..u, f y) (f t) t := by
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
lemma int_delta {F : ℝ → ℝ} (c : Continuous F) (l r : ℝ) :
    (∫ t in (0 : ℝ)..r, F t) - (∫ t in (0 : ℝ)..l, F t) = ∫ t in l..r, F t := by
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (c.intervalIntegrable 0 l) (c.intervalIntegrable l r)
  exact sub_eq_of_eq_add (by rw [add_comm]; exact h.symm)
lemma int_abs_bound {F : ℝ → ℝ} {l r C : ℝ} (c : Continuous F) (hl : l ≤ r)
    (h : ∀ t ∈ Icc l r, |F t| ≤ C) : |∫ t in l..r, F t| ≤ (r-l)*C := by
  refine (intervalIntegral.abs_integral_le_integral_abs hl).trans ?_
  have hh := intervalIntegral.integral_mono_on (μ := volume) hl (c.abs.intervalIntegrable l r) (intervalIntegrable_const (c := C)) h
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hh
lemma int_odd_zero {B : ℝ → ℝ} (hB : Continuous B) (ho : ∀ t, B (-t) = -B t) (r : ℝ) : ∫ t in (-r)..r, B t = 0 := by
  have hh := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := r) B
  rw [neg_zero] at hh
  simp_rw [ho, intervalIntegral.integral_neg] at hh
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hB.intervalIntegrable (-r) 0) (hB.intervalIntegrable 0 r), ← hh, neg_add_cancel]

noncomputable def f (x : ℝ) := (3*x-x^3)/2
noncomputable def w (t : ℝ) := Real.sinh (Real.sqrt 3 * t / 2)
noncomputable def v (t : ℝ) := Real.cosh (Real.sqrt 3 * t / 2) * (Real.sqrt 3 / 2)
noncomputable def q (t : ℝ) := Real.sqrt (3 + 4*w t ^ 2)
noncomputable def x (t : ℝ) := 2 * w t / q t
noncomputable def a (t : ℝ) := 6 * v t / q t ^ 3
noncomputable def b (t : ℝ) := f (x t)
lemma q_pos (t : ℝ) : 0 < q t := by
  apply Real.sqrt_pos.2
  positivity
lemma q_sq (t : ℝ) : q t ^ 2 = 3 + 4*w t ^ 2 := by
  apply Real.sq_sqrt
  positivity
lemma v_sq (t : ℝ) : v t ^ 2 = 3 * (1 + w t ^ 2) / 4 := by
  unfold v w
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt 3 * t / 2)]
lemma v_pos (t : ℝ) : 0 < v t := mul_pos (Real.cosh_pos _) (by positivity)
lemma a_pos (t : ℝ) : 0 < a t := by
  have hv := v_pos t
  unfold a
  exact div_pos (by positivity) (pow_pos (q_pos t) _)
lemma w_deriv (t : ℝ) : HasDerivAt w (v t) t := by
  have hh := (((hasDerivAt_id t).const_mul (Real.sqrt 3)).div_const 2).sinh
  change HasDerivAt w _ t at hh
  exact hh.congr_deriv (by simp [v])
lemma x_deriv (t : ℝ) : HasDerivAt x (a t) t := by
  have hv := w_deriv t
  have h0 : (fun s => 3 + 4 * w s ^ 2) t ≠ 0 := by dsimp; positivity
  have hq : HasDerivAt q (4*w t*v t/q t) t := by
    have hh := (((hv.pow 2).const_mul 4).const_add 3).sqrt h0
    change HasDerivAt q _ t at hh
    refine hh.congr_deriv ?_
    change 4 * (↑(2 : ℕ) * w t^1 * v t) / (2 * q t) = _
    ring
  have hh := (hv.const_mul 2).div hq (q_pos t).ne'
  change HasDerivAt x _ t at hh
  refine hh.congr_deriv ?_
  unfold a
  field_simp [(q_pos t).ne']
  linear_combination 2 * v t * q_sq t
lemma x_abs (t : ℝ) : |x t| < 1 := by
  have h : x t ^ 2 < 1 := by
    unfold x
    rw [div_pow, div_lt_one (pow_pos (q_pos t) _), q_sq]
    nlinarith
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
lemma f_factor (z : ℝ) : 1 - f z ^ 2 = (1-z^2)^2*(4-z^2)/4 := by unfold f; ring
lemma energy (t : ℝ) : a t ^ 2 + b t ^ 2 = 1 := by
  have h1 : 1 - x t ^ 2 = 3 / q t ^ 2 := by
    unfold x
    field_simp [(q_pos t).ne']
    linear_combination q_sq t
  have h2 : 4 - x t ^ 2 = 12 * (1 + w t ^ 2) / q t ^ 2 := by
    unfold x
    field_simp [(q_pos t).ne']
    linear_combination 4 * q_sq t
  have h3 := f_factor (x t)
  change 1-b t ^ 2 = _ at h3
  rw [h1, h2] at h3
  unfold a
  rw [div_pow, mul_pow, v_sq]
  field_simp [(q_pos t).ne'] at h3 ⊢
  nlinarith
lemma c_a : Continuous a := by
  unfold a v q w
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t
  exact (pow_pos (q_pos t) 3).ne'
lemma c_x : Continuous x := continuous_iff_continuousAt.mpr fun t => (x_deriv t).continuousAt
lemma c_b : Continuous b := by
  have cx := c_x
  unfold b f
  fun_prop
lemma a_deriv (t : ℝ) : HasDerivAt a (-(b t * ((3 - 3 * x t ^ 2)/2))) t := by
  have hv : DifferentiableAt ℝ v t := by unfold v; fun_prop
  have hq : DifferentiableAt ℝ q t := by
    apply DifferentiableAt.sqrt
    · unfold w; fun_prop
    · positivity
  have ha : HasDerivAt a (deriv a t) t := by
    apply DifferentiableAt.hasDerivAt
    apply DifferentiableAt.div (hv.const_mul 6) (hq.pow 3) (pow_pos (q_pos t) 3).ne'
  have hb : HasDerivAt b (((3 - 3 * x t ^ 2)/2) * a t) t := by
    have hh := ((((x_deriv t).const_mul 3).sub ((x_deriv t).pow 3)).div_const 2)
    change HasDerivAt b _ t at hh
    exact hh.congr_deriv (by norm_num; ring)
  have hh := (ha.pow 2).add (hb.pow 2)
  change HasDerivAt (fun s => a s ^ 2 + b s ^ 2) _ t at hh
  rw [show (fun s => a s ^ 2 + b s ^ 2) = fun _ => 1 from funext energy] at hh
  have ze : 2 * a t * deriv a t + 2 * b t * (((3 - 3 * x t ^ 2)/2) * a t) = 0 := by
    simpa using hh.unique (hasDerivAt_const t (1 : ℝ))
  apply ha.congr_deriv
  apply mul_left_cancel₀ (a_pos t).ne'
  linear_combination ze / 2
lemma w_ge (t : ℝ) (ht : 0 ≤ t) : t / 2 ≤ w t := by
  have h : Monotone (fun s => w s - s / 2) := by
    apply monotone_of_deriv_nonneg
    · exact fun s => ((w_deriv s).sub ((hasDerivAt_id s).div_const 2)).differentiableAt
    · intro s
      have hh := (w_deriv s).sub ((hasDerivAt_id s).div_const 2)
      change HasDerivAt (fun s => w s - s / 2) _ s at hh
      rw [hh.deriv]
      norm_num
      nlinarith [v_sq s, v_pos s, sq_nonneg (w s)]
  have h0 : w 0 = 0 := by simp [w]
  have hh := h ht
  dsimp at hh
  linarith
lemma x_ge0 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ x t :=
  div_nonneg (mul_nonneg (by norm_num) (by linarith [w_ge t ht])) (q_pos t).le
lemma x_odd (t : ℝ) : x (-t) = -x t := by
  have hw : w (-t) = -w t := by unfold w; rw [show Real.sqrt 3 * (-t) / 2 = -(Real.sqrt 3 * t / 2) by ring, Real.sinh_neg]
  unfold x q
  rw [hw, neg_sq]
  ring
lemma b_odd (t : ℝ) : b (-t) = -b t := by unfold b f; rw [x_odd]; ring
lemma b_le (t : ℝ) : |b t| ≤ 1 := by
  apply abs_le.mpr
  constructor <;> nlinarith [energy t, sq_nonneg (a t)]
lemma b_near (t : ℝ) (ht : 10000 ≤ t) : 1 - 1/1000000 ≤ b t := by
  have hx0 := x_ge0 t (by linarith)
  have hx1 := (abs_lt.mp (x_abs t)).2
  have hs : 9999/10000 < x t := by
    have hs : (9999/10000 : ℝ)^2 < x t ^ 2 := by
      change (9999/10000 : ℝ)^2 < (2*w t/q t)^2
      rw [div_pow (2*w t) (q t), lt_div_iff₀ (pow_pos (q_pos t) _), q_sq]
      have hh : 5000 ≤ w t := by linarith [w_ge t (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ w t + 5000 by linarith)]
    nlinarith
  have hf : 1 - b t = (1-x t)^2*(2+x t)/2 := by unfold b f; ring
  have h1 : (1-x t)^2 ≤ (1/10000 : ℝ)^2 := by nlinarith
  have h2 : (1-x t)^2*(2+x t) ≤ (1/10000 : ℝ)^2 * 3 :=
    mul_le_mul h1 (by linarith) (by positivity) (by positivity)
  linarith
lemma tail_cost (t : ℝ) (ht : 0 ≤ t) : 1 - x t ≤ 2*a t := by
  have hx0 := x_ge0 t ht
  have hx1 := (abs_lt.mp (x_abs t)).2
  have he : (1-x t)^2 * ((1+x t)^2 * (4-x t^2)) = 4*(1-b t^2) := by unfold b f; ring
  have hh : 4*a t ^ 2 = (1-x t)^2 * ((1+x t)^2 * (4-x t^2)) := by
    linear_combination 4 * energy t - he
  have hf : 1 ≤ (1+x t)^2 * (4-x t^2) := by
    have hl : 1 ≤ (1+x t)^2 := by nlinarith
    have hr : 1 ≤ 4-x t^2 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le hl hr
  have ha : (1-x t)^2 ≤ 4*a t ^ 2 := by
    rw [hh]
    exact le_mul_of_one_le_right (sq_nonneg _) hf
  nlinarith [a_pos t]

noncomputable def pack (X m0 m1 m2 m3 : ℝ) : Jet 3 :=
  (X, WithLp.toLp 2 ![X^3*m0/6-X^2*m1/2+X*m2/2-m3/6,
    X^2*m0/2-X*m1+m2/2, X*m0-m1, m0])
lemma deriv_pack_aux {U : ℝ → Fin 4 → ℝ} {d : Fin 4 → ℝ} {t : ℝ}
    (h : HasDerivAt U d t) : HasDerivAt (fun s => WithLp.toLp 2 (U s)) (WithLp.toLp 2 d) t := by
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
lemma pack_deriv {X M0 M1 M2 M3 : ℝ → ℝ} {t A B : ℝ}
    (hx : HasDerivAt X A t) (h0 : HasDerivAt M0 B t)
    (h1 : HasDerivAt M1 (X t*B) t) (h2 : HasDerivAt M2 (X t^2*B) t)
    (h3 : HasDerivAt M3 (X t^3*B) t) :
    HasDerivAt (fun s => pack (X s) (M0 s) (M1 s) (M2 s) (M3 s))
      (horizontalVelocity (pack (X t) (M0 t) (M1 t) (M2 t) (M3 t)) A B) t := by
  refine hx.prodMk (deriv_pack_aux (hasDerivAt_pi.mpr ?_))
  intro i
  fin_cases i
  · have hh := (((((hx.pow 3).mul h0).div_const 6).sub (((hx.pow 2).mul h1).div_const 2)).add ((hx.mul h2).div_const 2)).sub (h3.div_const 6)
    refine hh.congr_deriv ?_
    simp [pack]
    ring
  · have hh := (((hx.pow 2).mul h0).div_const 2).sub (hx.mul h1) |>.add (h2.div_const 2)
    refine hh.congr_deriv ?_
    simp [pack]
    ring
  · refine ((hx.mul h0).sub h1).congr_deriv ?_
    simp [pack]
  · exact h0
noncomputable def jetCoord (i : Fin 4) : Jet 3 →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ _)
lemma deriv_coord {P : ℝ → Jet 3} {t A B : ℝ}
    (h : HasDerivAt P (horizontalVelocity (P t) A B) t) (i : Fin 4) :
    HasDerivAt (fun s => (P s).2 i) (if hi : i.val < 3 then A * (P t).2 (Fin.succ (⟨i.val, hi⟩ : Fin 3)) else B) t := by
  exact (jetCoord i).hasFDerivAt.comp_hasDerivAt t h
lemma mkControls {P : ℝ → Jet 3} {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (h : ∀ t, HasDerivAt P (horizontalVelocity (P t) (A t) (B t)) t) : HasHorizontalControls P A B := by
  have hP := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have hV : Continuous (fun t => horizontalVelocity (P t) (A t) (B t)) := by
    unfold horizontalVelocity
    refine hA.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_))
    by_cases hi : (i : ℕ) < 3
    · simp only [dif_pos hi]
      exact hA.mul ((jetCoord _).continuous.comp hP)
    · simpa only [dif_neg hi] using hB
  have hc : ContDiff ℝ 1 P := contDiff_one_iff_deriv.mpr ⟨fun t => (h t).differentiableAt, by
    rw [show deriv P = _ from funext fun t => (h t).deriv]
    exact hV⟩
  exact ⟨hc.contDiffOn.absolutelyContinuousOnInterval, hA.intervalIntegrable _ _, hB.intervalIntegrable _ _, ae_of_all _ fun t _ => h t⟩
noncomputable def mom (n : ℕ) (t : ℝ) := ∫ s in (0 : ℝ)..t, x s ^ n * b s
lemma cmomRate (n : ℕ) : Continuous fun s => x s ^ n * b s := (c_x.pow n).mul c_b
lemma mom_deriv (n : ℕ) (t : ℝ) : HasDerivAt (mom n) (x t ^ n * b t) t := primitive_deriv (cmomRate n) 0 t
noncomputable def jet (t : ℝ) : Jet 3 := pack (x t) (mom 0 t) (mom 1 t) (mom 2 t) (mom 3 t)
lemma jet_deriv (t : ℝ) : HasDerivAt jet (horizontalVelocity (jet t) (a t) (b t)) t :=
  pack_deriv (x_deriv t) (by simpa using mom_deriv 0 t) (by simpa using mom_deriv 1 t) (mom_deriv 2 t) (mom_deriv 3 t)
lemma jet_geodesic : IsUnitSpeedGeodesic jet := by
  let F : Polynomial ℝ := Polynomial.C (3/2) * Polynomial.X - Polynomial.C (1/2) * Polynomial.X^3
  have hF (z : ℝ) : F.eval z = f z := by simp [F, f]; ring
  have hD (z : ℝ) : F.derivative.eval z = (3-3*z^2)/2 := by
    simp [F, Polynomial.derivative_mul, Polynomial.derivative_pow]
    ring
  refine ⟨F,a,?_,fun t => ?_⟩
  · dsimp [F]; compute_degree!
  · change HasDerivAt jet (horizontalVelocity (jet t) (a t) (F.eval (x t))) t ∧ _ ∧ _
    change _ ∧ HasDerivAt a (-(F.eval (x t)*F.derivative.eval (x t))) t ∧ a t^2 + F.eval (x t)^2 = 1
    rw [hF, hD]
    exact ⟨jet_deriv t, a_deriv t, energy t⟩

lemma ac_comp {P Q : Type*} [PseudoMetricSpace P] [PseudoMetricSpace Q] {p : ℝ → P}
    {f : P → Q} {c : NNReal} {s : Set P} {l r : ℝ} (hf : LipschitzOnWith c f s)
    (hp : AbsolutelyContinuousOnInterval p l r) (hs : MapsTo p (uIcc l r) s) :
    AbsolutelyContinuousOnInterval (f ∘ p) l r := by
  rw [absolutelyContinuousOnInterval_iff] at hp ⊢
  intro ε he
  obtain ⟨δ, hδ, H⟩ := hp (ε / ((c : ℝ) + 1)) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨n,I⟩ hi ht
  have hh := H (n,I) hi ht
  have h0 : 0 ≤ (c : ℝ) := c.coe_nonneg
  calc
    _ ≤ ∑ i ∈ Finset.range n, (c : ℝ) * dist (p (I i).1) (p (I i).2) :=
      Finset.sum_le_sum fun i hi' => hf.dist_le_mul _ (hs (hi.1 i hi').1) _ (hs (hi.1 i hi').2)
    _ < ε := by
      rw [← Finset.mul_sum]
      have hb := (lt_div_iff₀ (by positivity : 0 < (c : ℝ) + 1)).mp hh
      dsimp at hb
      linarith [Finset.sum_nonneg (fun (i : ℕ) (_ : i ∈ Finset.range n) => dist_nonneg (x := p (I i).1) (y := p (I i).2))]
lemma ac_first {P : ℝ → Jet 3} (h : AbsolutelyContinuousOnInterval P 0 1) :
    AbsolutelyContinuousOnInterval (fun s => (P s).1) 0 1 :=
  ac_comp LipschitzWith.prod_fst.lipschitzOnWith h (mapsTo_univ _ _)
lemma ac_coord {P : ℝ → Jet 3} (h : AbsolutelyContinuousOnInterval P 0 1) (i : Fin 4) :
    AbsolutelyContinuousOnInterval (fun s => (P s).2 i) 0 1 :=
  ac_comp (jetCoord i).lipschitz.lipschitzOnWith h (mapsTo_univ _ _)
lemma ac_const (c : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 1 := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 0)
  intro u hu v hv
  simp
lemma ae_ne_real (r : ℝ) : ∀ᵐ t ∂volume, t ≠ r := by
  simpa using (measure_eq_zero_iff_ae_notMem (μ := volume) (s := ({r} : Set ℝ))).mp (by simp)
lemma acFTC {p d : ℝ → ℝ} {l r : ℝ} (h : l ≤ r) (hp : AbsolutelyContinuousOnInterval p l r)
    (hd : ∀ᵐ t ∂volume, t ∈ Ioo l r → HasDerivAt p (d t) t) :
    (∫ t in l..r, d t) = p r - p l := by
  rw [← hp.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hd, ae_ne_real r] with t ht hne hm
  rw [uIoc_of_le h] at hm
  exact (ht ⟨hm.1, lt_of_le_of_ne hm.2 hne⟩).deriv.symm
noncomputable def sp (A B : ℝ) := Real.sqrt (A^2+B^2)
lemma speed_ge (A B u v : ℝ) (h : u^2+v^2 ≤ 1) : u*A+v*B ≤ sp A B := by
  have hp : 0 ≤ A^2+B^2 := by positivity
  have hh : (u*A+v*B)^2 ≤ A^2+B^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hp, sq_nonneg (u*B-v*A)]
  rw [← Real.sq_sqrt hp] at hh
  have hs := Real.sqrt_nonneg (A^2+B^2)
  unfold sp
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < (u*A+v*B) + Real.sqrt (A^2+B^2) by linarith)]
lemma speed_le (A B : ℝ) : sp A B ≤ |A|+|B| := by
  unfold sp
  apply (Real.sqrt_le_left (by positivity)).2
  nlinarith [sq_abs A, sq_abs B, mul_nonneg (abs_nonneg A) (abs_nonneg B)]
lemma sp_int {A B : ℝ → ℝ} {l r : ℝ} (ha : IntervalIntegrable A volume l r)
    (hb : IntervalIntegrable B volume l r) : IntervalIntegrable (fun t => sp (A t) (B t)) volume l r := by
  rw [intervalIntegrable_iff] at ha hb ⊢
  apply (ha.norm.add hb.norm).mono'
  · unfold sp
    exact Real.continuous_sqrt.comp_aestronglyMeasurable ((ha.aestronglyMeasurable.pow 2).add (hb.aestronglyMeasurable.pow 2))
  · filter_upwards with t
    change |sp (A t) (B t)| ≤ |A t|+|B t|
    rw [abs_of_nonneg (show 0 ≤ sp (A t) (B t) from Real.sqrt_nonneg _)]
    exact speed_le (A t) (B t)
lemma escape {A B X : ℝ → ℝ} (ha : IntervalIntegrable A volume 0 1) (hb : IntervalIntegrable B volume 0 1)
    (hac : AbsolutelyContinuousOnInterval X 0 1)
    (hd : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt X (A t) t)
    (hX0 : |X 0| ≤ 1) (he : ∃ t ∈ Icc (0 : ℝ) 1, 2 < |X t|)
    (hy : (1-1/1000000)*201 ≤ ∫ t in (0 : ℝ)..1, B t) :
    (201 : ℝ) ≤ ∫ t in (0 : ℝ)..1, sp (A t) (B t) := by
  obtain ⟨τ, hτ, hbad⟩ := he
  have hsets : uIcc 0 τ ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hτ.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hτ.2
  have hd' : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) τ → HasDerivAt X (A t) t := by
    filter_upwards [hd] with t ht hmem
    exact ht ⟨hmem.1,hmem.2.trans_le hτ.2⟩
  have heq := acFTC hτ.1 (hac.mono hsets) hd'
  have hp := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := A) hτ.1
  have hd : |X τ| ≤ |X τ-X 0|+|X 0| := by simpa using abs_sub_le (X τ) (X 0) 0
  have hh : (1 : ℝ) ≤ ∫ t in (0 : ℝ)..τ, |A t| := by
    rw [heq] at hp
    linarith
  have hm : (∫ t in (0 : ℝ)..τ, |A t|) ≤ ∫ t in (0 : ℝ)..1, |A t| := by
    exact intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2 (ae_of_all _ (fun _ => abs_nonneg _)) ha.abs
  have hcut : (∫ t in (0 : ℝ)..1, ((1/1000)*|A t|+(1-1/1000000)*B t)) ≤ ∫ t in (0 : ℝ)..1, sp (A t) (B t) := by
    refine intervalIntegral.integral_mono_on zero_le_one ((ha.abs.const_mul _).add (hb.const_mul _)) (sp_int ha hb) ?_
    intro t _
    have hh := speed_ge |A t| (B t) (1/1000) (1-1/1000000) (by norm_num)
    unfold sp at hh ⊢
    rwa [sq_abs] at hh
  rw [intervalIntegral.integral_add (ha.abs.const_mul _) (hb.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hcut
  linarith
lemma cc_upper {p q : Jet 3} {P : ℝ → Jet 3} {A B : ℝ → ℝ} (h0 : P 0 = p) (h1 : P 1=q)
    (hg : HasHorizontalControls P A B) : ccDist p q ≤ (↑(∫ t in (0 : ℝ)..1, sp (A t) (B t)) : EReal) := by
  apply sInf_le
  exact ⟨P,A,B,h0,h1,hg,rfl⟩
lemma cc_lower {p q : Jet 3} {C : ℝ}
    (h : ∀ (P : ℝ → Jet 3) (A B : ℝ → ℝ), P 0 = p → P 1 = q → HasHorizontalControls P A B → C ≤ ∫ t in (0 : ℝ)..1, sp (A t) (B t)) :
    (C : EReal) ≤ ccDist p q := by
  apply le_sInf
  rintro _ ⟨P,A,B,h0,h1,hc,rfl⟩
  exact EReal.coe_le_coe_iff.mpr (h P A B h0 h1 hc)

noncomputable def g (z : ℝ) := Real.sqrt (1-f z ^ 2)
noncomputable def H (z : ℝ) := ∫ s in (0 : ℝ)..z, g s
noncomputable def cal (p : Jet 3) := H p.1 + f p.1 * p.2 3 +
  ((3*p.1^2-3)/2)*p.2 2 - 3*p.1*p.2 1 + 3*p.2 0
lemma c_g : Continuous g := by unfold g f; fun_prop
lemma d_H (t : ℝ) : HasDerivAt H (g t) t := primitive_deriv c_g 0 t
lemma cd_H : ContDiff ℝ 1 H := contDiff_one_iff_deriv.mpr ⟨fun t => (d_H t).differentiableAt, by
    rw [show deriv H = g from funext fun t => (d_H t).deriv]
    exact c_g⟩
lemma cal_deriv {P : ℝ → Jet 3} {t A B : ℝ}
    (h : HasDerivAt P (horizontalVelocity (P t) A B) t) :
    HasDerivAt (fun s => cal (P s)) (g (P t).1*A+f (P t).1*B) t := by
  have hx : HasDerivAt (fun s => (P s).1) A t := h.fst
  have h0 : HasDerivAt (fun s => (P s).2 0) (A*(P t).2 1) t := deriv_coord h 0
  have h1 : HasDerivAt (fun s => (P s).2 1) (A*(P t).2 2) t := deriv_coord h 1
  have h2 : HasDerivAt (fun s => (P s).2 2) (A*(P t).2 3) t := deriv_coord h 2
  have h3 : HasDerivAt (fun s => (P s).2 3) B t := deriv_coord h 3
  have hc := (((d_H _).comp t hx).add ((((hx.const_mul 3).sub (hx.pow 3)).div_const 2).mul h3)).add
    (((((hx.pow 2).const_mul 3).sub_const 3).div_const 2).mul h2)
  have hd := (hc.sub ((hx.const_mul 3).mul h1)).add (h0.const_mul 3)
  change HasDerivAt (fun s => cal (P s)) _ t at hd
  apply hd.congr_deriv
  norm_num [f]
  ring
lemma cal_norm {X : ℝ} (h : |X| ≤ 2) : g X ^ 2 + f X ^ 2 = 1 := by
  have hx : 0 ≤ 4-X^2 := by have hh := abs_le.mp h; nlinarith
  unfold g
  rw [Real.sq_sqrt (by rw [f_factor]; positivity)]
  ring
lemma g_eq_a (t : ℝ) : g (x t) = a t := by
  have hh : 1-f (x t)^2 = a t^2 := by have he := energy t; change a t^2 + f (x t)^2 = 1 at he; linarith
  rw [g, hh, Real.sqrt_sq (a_pos t).le]
set_option maxHeartbeats 1000000 in
lemma ac_cal {P : ℝ → Jet 3} (hp : AbsolutelyContinuousOnInterval P 0 1)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, |(P t).1| ≤ 2) : AbsolutelyContinuousOnInterval (fun s => cal (P s)) 0 1 := by
  have hx := ac_first hp
  have hu := ac_coord hp
  have hc : ContDiffOn ℝ 1 H (Icc (-2) 2) := cd_H.contDiffOn
  obtain ⟨K,hL⟩ := hc.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  have hH : AbsolutelyContinuousOnInterval (fun s => H (P s).1) 0 1 := by
    exact ac_comp (f := H) (p := fun s => (P s).1) hL hx (by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact abs_le.mp (hs t ht))
  have h2 := hx.fun_mul hx
  have h3 := h2.fun_mul hx
  have hF : AbsolutelyContinuousOnInterval (fun s => f (P s).1) 0 1 := by
    simpa only [f, pow_succ, pow_one, pow_zero, one_mul, div_eq_inv_mul] using
      (((hx.const_mul 3).fun_sub h3).const_mul 2⁻¹)
  have hK : AbsolutelyContinuousOnInterval (fun s => (3*(P s).1^2-3)/2) 0 1 := by
    simpa only [pow_two, div_eq_inv_mul] using ((((h2.const_mul 3).fun_sub (ac_const 3)).const_mul 2⁻¹))
  exact (((hH.fun_add (hF.fun_mul (hu 3))).fun_add (hK.fun_mul (hu 2))).fun_sub ((hx.const_mul 3).fun_mul (hu 1))).fun_add ((hu 0).const_mul 3)
lemma cal_le {P : ℝ → Jet 3} {A B : ℝ → ℝ} (hp : HasHorizontalControls P A B)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, |(P t).1| ≤ 2) :
    cal (P 1) - cal (P 0) ≤ ∫ t in (0 : ℝ)..1, sp (A t) (B t) := by
  have hc := ac_cal hp.1 hs
  rw [← hc.integral_deriv_eq_sub]
  apply intervalIntegral.integral_mono_ae_restrict zero_le_one hc.intervalIntegrable_deriv (sp_int hp.2.1 hp.2.2.1)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1)),
    ae_mono Measure.restrict_le_self hp.2.2.2,
    ae_mono Measure.restrict_le_self (ae_ne_real 0), ae_mono Measure.restrict_le_self (ae_ne_real 1)] with t ht hd h0 h1
  rw [(cal_deriv (hd ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩)).deriv]
  exact speed_ge _ _ _ _ (cal_norm (hs t ht)).le
lemma cal_jet (l r : ℝ) : cal (jet r) - cal (jet l) = r-l := by
  have hh (t : ℝ) : HasDerivAt (fun s => cal (jet s)) 1 t := by
    refine (cal_deriv (jet_deriv t)).congr_deriv ?_
    change g (x t)*a t + f (x t)*b t = 1
    rw [g_eq_a]
    change a t*a t+b t*b t=1
    simpa [pow_two] using energy t
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t) (intervalIntegrable_const (c := (1 : ℝ)))]
  simp
lemma long_min : ccDist (jet 10000) (jet 10201) = ((201 : ℝ) : EReal) := by
  apply le_antisymm
  · let L (t : ℝ) := 10000+201*t
    let A (t : ℝ) := a (L t)*201
    let B (t : ℝ) := b (L t)*201
    have dL (t : ℝ) : HasDerivAt L 201 t := by simpa [L] using ((hasDerivAt_id t).const_mul 201).const_add 10000
    have dj (t : ℝ) : HasDerivAt (jet ∘ L) (horizontalVelocity (jet (L t)) (A t) (B t)) t := by
      have dm (n : ℕ) : HasDerivAt (fun s => mom n (L s)) (x (L t)^n * B t) t := by
        have hh := (mom_deriv n (L t)).comp t (dL t)
        change HasDerivAt (fun s => mom n (L s)) _ t at hh
        exact hh.congr_deriv (by dsimp [B]; ring)
      exact pack_deriv ((x_deriv _).comp t (dL t)) (by simpa using dm 0)
        (by simpa using dm 1) (dm 2) (dm 3)
    have cL : Continuous L := by unfold L; fun_prop
    have cA : Continuous A := (c_a.comp cL).mul continuous_const
    have cB : Continuous B := (c_b.comp cL).mul continuous_const
    have hc := mkControls cA cB dj
    have hu := cc_upper (P := jet ∘ L) (p := jet 10000) (q := jet 10201) (by norm_num [L,Function.comp_def]) (by norm_num [L,Function.comp_def]) hc
    have hs (t : ℝ) : sp (A t) (B t) = 201 := by
      have hh : (A t)^2+(B t)^2=(201:ℝ)^2 := by
        dsimp only [A, B]
        linear_combination (201:ℝ)^2 * energy (L t)
      unfold sp
      rw [hh,Real.sqrt_sq (by norm_num)]
    simpa [hs] using hu
  · apply cc_lower
    intro P A B h0 h1 hc
    by_cases hs : ∀ t ∈ Icc (0 : ℝ) 1, |(P t).1| ≤ 2
    · have hh := cal_le hc hs
      rw [h0,h1,cal_jet] at hh
      norm_num at hh
      exact hh
    · push Not at hs
      have hI : (1-1/1000000)*201 ≤ ∫ t in (10000 : ℝ)..10201, b t := by
        have hh : (∫ _ in (10000 : ℝ)..10201, (1-1/1000000 : ℝ)) ≤ ∫ t in (10000 : ℝ)..10201, b t :=
          intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (c_b.intervalIntegrable _ _) fun t ht => b_near t ht.1
        norm_num [intervalIntegral.integral_const,smul_eq_mul] at hh ⊢
        exact hh
      have hb := acFTC zero_le_one (ac_coord hc.1 3) (d := B) (by
        filter_upwards [hc.2.2.2] with t ht hi
        exact deriv_coord (ht hi) 3)
      have hB : (∫ t in (0 : ℝ)..1, B t) = ∫ t in (10000 : ℝ)..10201, b t := by
        rw [hb,h0,h1]
        change mom 0 10201 - mom 0 10000 = _
        simpa [mom] using int_delta c_b 10000 10201
      apply escape hc.2.1 hc.2.2.1 (ac_first hc.1) _ _ hs (by rwa [hB])
      · filter_upwards [hc.2.2.2] with t ht hi
        exact (ht hi).fst
      · rw [h0]; exact (x_abs _).le

noncomputable def rampRate (t : ℝ) := max (6*t*(1-t)) 0
noncomputable def ramp (t : ℝ) := ∫ s in (0 : ℝ)..t, rampRate s
lemma rate_cont : Continuous rampRate := by unfold rampRate; fun_prop
lemma rate_deriv (t : ℝ) : HasDerivAt ramp (rampRate t) t := primitive_deriv rate_cont 0 t
lemma rate_zero (t : ℝ) (h : t ≤ 0 ∨ 1 ≤ t) : rampRate t = 0 := by
  apply max_eq_right
  rcases h with h|h
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
lemma ramp_low {t : ℝ} (h : t ≤ 0) : ramp t = 0 := by
  unfold ramp
  rw [intervalIntegral.integral_symm]
  have he : (∫ s in t..(0 : ℝ), rampRate s) = ∫ _ in t..(0 : ℝ), (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    exact fun s hs => rate_zero s (Or.inl hs.2)
  simp [he]
lemma ramp_one : ramp 1 = 1 := by
  have h : (∫ t in (0 : ℝ)..1, rampRate t) = ∫ t in (0 : ℝ)..1, (6*t-6*t^2) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    unfold rampRate
    rw [max_eq_left (mul_nonneg (by linarith [ht.1]) (by linarith [ht.2]))]
    ring
  unfold ramp
  rw [h, intervalIntegral.integral_sub ((show Continuous fun t : ℝ => 6*t by fun_prop).intervalIntegrable _ _) ((show Continuous fun t : ℝ => 6*t^2 by fun_prop).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [show (fun t : ℝ => t) = (fun t => t^1) by ext t; simp, integral_pow, integral_pow]
  norm_num
lemma ramp_high {t : ℝ} (h : 1 ≤ t) : ramp t = 1 := by
  have he : (∫ s in (1 : ℝ)..t, rampRate s) = ∫ _ in (1 : ℝ)..t, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    exact fun s hs => rate_zero s (Or.inr hs.1)
  have hh := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (rate_cont.intervalIntegrable (0 : ℝ) 1) (rate_cont.intervalIntegrable 1 t)
  change ramp 1 + _ = ramp t at hh
  simpa [he, ramp_one] using hh.symm
noncomputable def step (i t : ℝ) := ramp (11*t-i)
noncomputable def rate (i t : ℝ) := 11 * rampRate (11*t-i)
lemma step_deriv (i t : ℝ) : HasDerivAt (step i) (rate i t) t := by
  have hh := (rate_deriv (11*t-i)).comp t (((hasDerivAt_id t).const_mul 11).sub_const i)
  change HasDerivAt (step i) (rampRate (11*t-i) * (11*1)) t at hh
  exact hh.congr_deriv (by simp [rate, mul_comm])
lemma step_low {i t : ℝ} (h : 11*t ≤ i) : step i t = 0 := ramp_low (by linarith)
lemma step_high {i t : ℝ} (h : i+1 ≤ 11*t) : step i t = 1 := ramp_high (by linarith)
lemma rate_support {i t : ℝ} (h : rate i t ≠ 0) : i < 11*t ∧ 11*t < i+1 := by
  constructor <;> by_contra! hh <;> apply h <;> unfold rate
  · rw [rate_zero _ (Or.inl (by linarith)), mul_zero]
  · rw [rate_zero _ (Or.inr (by linarith)), mul_zero]
lemma rate_c (i : ℝ) : Continuous (rate i) := by unfold rate rampRate; fun_prop
lemma rate_integral {i : ℝ} (h0 : 0 ≤ i) (h1 : i ≤ 10) : ∫ s in (0 : ℝ)..1, rate i s = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => step_deriv i t) ((rate_c i).intervalIntegrable _ _)]
  rw [step_high (by linarith), step_low (by linarith), sub_zero]
lemma rate_nonneg (i t : ℝ) : 0 ≤ rate i t := mul_nonneg (by norm_num) (le_max_right _ _)
noncomputable def horiz (l r : ℝ) (i : Fin 6) : ℝ := ![-20-l,10,11,9,10,r-20] i
noncomputable def node (i : Fin 5) : ℝ := ![-20,-10,1,10,20] i
noncomputable def Xpath (l r t : ℝ) : ℝ := l + ∑ j : Fin 6, horiz l r j * step (2*(j.val : ℝ)) t
lemma at_plateau (l r t : ℝ) (j : Fin 5) (hj : rate (2*(j.val : ℝ)+1) t ≠ 0) :
    Xpath l r t = node j := by
  obtain ⟨h0, h1⟩ := rate_support hj
  fin_cases j <;> norm_num at h0 h1 <;>
    norm_num [Xpath, horiz, node, Fin.sum_univ_succ] <;>
    (repeat' first | rw [step_low (by linarith)] | rw [step_high (by linarith)]) <;> ring
noncomputable def hm (l r t : ℝ) : ℝ := ∑ j : Fin 6, horiz l r j * rate (2*(j.val : ℝ)) t
noncomputable def vm (W : Fin 5 → ℝ) (t : ℝ) : ℝ := ∑ j : Fin 5, W j * rate (2*(j.val : ℝ)+1) t
noncomputable def mp (W : Fin 5 → ℝ) (m : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  m + ∑ j : Fin 5, (node j ^ n * W j) * step (2*(j.val : ℝ)+1) t
lemma Xpath_deriv (l r t : ℝ) : HasDerivAt (Xpath l r) (hm l r t) t := by
  unfold Xpath hm
  exact (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (step_deriv (2*(i.val : ℝ)) t).const_mul (horiz l r i)).const_add l
lemma mp_deriv (l r : ℝ) (W : Fin 5 → ℝ) (m : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (mp W m n) (Xpath l r t ^ n * vm W t) t := by
  unfold mp
  refine ((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (step_deriv (2*(i.val : ℝ)+1) t).const_mul (node i ^ n * W i)).const_add m).congr_deriv ?_
  rw [vm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : rate (2*(i.val : ℝ)+1) t = 0
  · simp [hi]
  · rw [at_plateau l r t i hi]; ring
lemma Xpath_zero (l r : ℝ) : Xpath l r 0 = l := by
  have hl (i : Fin 6) : 11 * (0 : ℝ) ≤ 2*(i.val : ℝ) := by norm_num <;> positivity
  simp [Xpath, step_low (hl _)]
lemma Xpath_one (l r : ℝ) : Xpath l r 1 = r := by
  norm_num [Xpath, horiz, Fin.sum_univ_succ]
  repeat' rw [step_high (by norm_num)]
  ring
lemma mp_zero (W : Fin 5 → ℝ) (m : ℝ) (n : ℕ) : mp W m n 0 = m := by
  have hl (i : Fin 5) : 11 * (0 : ℝ) ≤ 2*(i.val : ℝ)+1 := by norm_num <;> positivity
  simp [mp, step_low (hl _)]
lemma mp_one (W : Fin 5 → ℝ) (m : ℝ) (n : ℕ) : mp W m n 1 = m + ∑ j : Fin 5, node j ^ n * W j := by
  have hl (i : Fin 5) : 2*(i.val : ℝ)+1+1 ≤ 11*(1 : ℝ) := by fin_cases i <;> norm_num
  simp [mp, step_high (hl _)]
lemma sum_c {ι : Type*} [Fintype ι] (W i : ι → ℝ) : Continuous fun t => ∑ j, W j * rate (i j) t :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (rate_c (i j))
lemma int_cost {ι : Type*} [Fintype ι] (W i : ι → ℝ) (hi : ∀ j, 0 ≤ i j ∧ i j ≤ 10) :
    (∫ t in (0 : ℝ)..1, |∑ j, W j * rate (i j) t|) ≤ ∑ j, |W j| := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1) zero_le_one
    ((sum_c W i).abs.intervalIntegrable _ _) ((sum_c (fun j => |W j|) i).intervalIntegrable _ _)
    (by intro t ht; simpa [abs_mul, abs_of_nonneg (rate_nonneg _ _)] using Finset.abs_sum_le_sum_abs (fun j => W j * rate (i j) t) Finset.univ)
  refine h.trans_eq ?_
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul, rate_integral (hi j).1 (hi j).2, mul_one]
  · exact fun j _ => (continuous_const.mul (rate_c (i j))).intervalIntegrable _ _
lemma path_bound (l r : ℝ) (W : Fin 5 → ℝ) (m : ℕ → ℝ) :
    ccDist (pack l (m 0) (m 1) (m 2) (m 3)) (pack r
      (mp W (m 0) 0 1) (mp W (m 1) 1 1) (mp W (m 2) 2 1) (mp W (m 3) 3 1)) ≤
    (↑((∑ j, |horiz l r j|)+(∑ j, |W j|)) : EReal) := by
  let P (t : ℝ) := pack (Xpath l r t) (mp W (m 0) 0 t) (mp W (m 1) 1 t) (mp W (m 2) 2 t) (mp W (m 3) 3 t)
  have hd (t : ℝ) : HasDerivAt P (horizontalVelocity (P t) (hm l r t) (vm W t)) t :=
    pack_deriv (Xpath_deriv l r t) (by simpa using mp_deriv l r W (m 0) 0 t)
      (by simpa using mp_deriv l r W (m 1) 1 t) (mp_deriv l r W (m 2) 2 t) (mp_deriv l r W (m 3) 3 t)
  have hA : Continuous (hm l r) := sum_c _ _
  have hB : Continuous (vm W) := sum_c _ _
  refine (cc_upper (P := P) (p := pack l (m 0) (m 1) (m 2) (m 3))
    (q := pack r (mp W (m 0) 0 1) (mp W (m 1) 1 1) (mp W (m 2) 2 1) (mp W (m 3) 3 1))
    (by simp [P,Xpath_zero,mp_zero]) (by simp [P,Xpath_one]) (mkControls hA hB hd)).trans ?_
  apply EReal.coe_le_coe_iff.mpr
  have h : (∫ t in (0 : ℝ)..1, sp (hm l r t) (vm W t)) ≤ ∫ t in (0 : ℝ)..1, |hm l r t|+|vm W t| :=
    intervalIntegral.integral_mono_on zero_le_one
      (sp_int (hA.intervalIntegrable 0 1) (hB.intervalIntegrable 0 1))
      ((hA.abs.add hB.abs).intervalIntegrable 0 1) (fun t _ => speed_le (hm l r t) (vm W t))
  rw [intervalIntegral.integral_add (hA.abs.intervalIntegrable _ _) (hB.abs.intervalIntegrable _ _)] at h
  exact h.trans (add_le_add (int_cost _ _ (fun j : Fin 6 => by fin_cases j <;> norm_num))
    (int_cost _ _ (fun j : Fin 5 => by fin_cases j <;> norm_num)))
noncomputable def weight (y d1 d2 d3 : ℝ) (i : Fin 5) : ℝ :=
  let p := (4*d1/10 - d3/1000)/6
  let q := (d3/1000 - d1/10)/12
  let e := d2/600
  ![-q+e,-p-e,y,p-e,q+e] i
lemma weight_match (y d1 d2 d3 : ℝ) :
    (∑ j : Fin 5, node j ^ 0 * weight y d1 d2 d3 j) = y ∧
    (∑ j : Fin 5, node j ^ 1 * weight y d1 d2 d3 j) = y+d1 ∧
    (∑ j : Fin 5, node j ^ 2 * weight y d1 d2 d3 j) = y+d2 ∧
    (∑ j : Fin 5, node j ^ 3 * weight y d1 d2 d3 j) = y+d3 := by
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num [Fin.sum_univ_succ, weight, node] <;> ring
lemma abs_horiz (l r : ℝ) (hl : |l| ≤ 1) (hr : |r| ≤ 1) :
    ∑ j : Fin 6, |horiz l r j| ≤ 82 := by
  have hl := abs_le.mp hl
  have hr := abs_le.mp hr
  norm_num [Fin.sum_univ_succ, horiz]
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  linarith
lemma abs_weight (y d1 d2 d3 : ℝ) (h1 : |d1| ≤ 206) (h2 : |d2| ≤ 206) (h3 : |d3| ≤ 206) :
    ∑ j : Fin 5, |weight y d1 d2 d3 j| ≤ |y|+36 := by
  let p : ℝ := (4*d1/10 - d3/1000)/6
  let q : ℝ := (d3/1000 - d1/10)/12
  let e : ℝ := d2/600
  have h1 := abs_le.mp h1
  have h2 := abs_le.mp h2
  have h3 := abs_le.mp h3
  have hp : |p| ≤ 14 := abs_le.mpr ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
  have hq : |q| ≤ 2 := abs_le.mpr ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have he : |e| ≤ 1 := abs_le.mpr ⟨by dsimp [e]; linarith, by dsimp [e]; linarith⟩
  have h0 := abs_add_le (-q) e
  have h4 := abs_add_le q e
  have h5 := abs_sub (-p) e
  have h6 := abs_sub p e
  rw [abs_neg] at h0 h5
  simp only [Fin.sum_univ_succ, weight, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
  change |-q+e| + (|-p-e| + (|y| + (|p-e| + |q+e|))) ≤ _
  linarith
lemma power_error {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) (n : ℕ) : |z^n-1| ≤ n*(1-z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp0 : 0 ≤ z ^ n := pow_nonneg h0 _
    have hp1 : z ^ n ≤ 1 := pow_le_one₀ h0 h1
    rw [pow_succ, show z ^ n * z - 1 = z ^ n * (z - 1) + (z ^ n - 1) by ring, Nat.cast_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hp0, abs_of_nonpos (sub_nonpos.mpr h1)]
    have hx := mul_le_mul_of_nonneg_right hp1 (sub_nonneg.mpr h1)
    linarith
noncomputable def Δ (j : ℕ) (t : ℝ) := mom j t - mom j (-100)
lemma delta_eq (j : ℕ) (t : ℝ) : Δ j t = ∫ s in (-100 : ℝ)..t, x s ^ j * b s := int_delta (cmomRate j) _ _
lemma delta_zero (t : ℝ) : Δ 0 t = ∫ s in (100 : ℝ)..t, b s := by
  rw [delta_eq]
  simp only [pow_zero, one_mul]
  have hh := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (c_b.intervalIntegrable (-100) 100) (c_b.intervalIntegrable 100 t)
  rwa [int_odd_zero c_b b_odd, zero_add, eq_comm] at hh
lemma delta_err (t : ℝ) (ht : 100 ≤ t) (j : ℕ) (hj : j ≤ 3) : |Δ j t - Δ 0 t| ≤ 206 := by
  have hJ : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  have h := int_abs_bound (cmomRate j) (l := -100) (r := 100) (C := 1) (by norm_num) (by
    intro s _
    rw [abs_mul, abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (x_abs s).le) (abs_nonneg _) (b_le s))
  norm_num at h
  have e (s : ℝ) (hs : s ∈ Icc (100 : ℝ) t) : |x s^j*b s-b s| ≤ 6*a s := by
    have hx := x_ge0 s (by linarith [hs.1])
    rw [show x s^j*b s-b s=(x s^j-1)*b s by ring,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (b_le s)).trans ?_
    refine (power_error hx (abs_lt.mp (x_abs s)).2.le j).trans ?_
    calc
      _ ≤ 3*(1-x s) := mul_le_mul_of_nonneg_right hJ (by linarith [(abs_lt.mp (x_abs s)).2])
      _ ≤ _ := by linarith [tail_cost s (by linarith [hs.1])]
  have hb : (∫ s in (100 : ℝ)..t, |x s^j*b s-b s|) ≤ ∫ s in (100 : ℝ)..t, 6*a s :=
    intervalIntegral.integral_mono_on ht (((cmomRate j).sub c_b).abs.intervalIntegrable _ _)
      ((continuous_const.mul c_a).intervalIntegrable _ _) e
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => x_deriv s) (c_a.intervalIntegrable _ _)] at hb
  have hc := (intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun s => x s^j*b s-b s) ht).trans hb
  rw [intervalIntegral.integral_sub ((cmomRate j).intervalIntegrable _ _) (c_b.intervalIntegrable _ _)] at hc
  have hd : Δ j t - Δ 0 t = (∫ s in (-100 : ℝ)..100, x s^j*b s) + ((∫ s in (100 : ℝ)..t, x s^j*b s)-(∫ s in (100 : ℝ)..t, b s)) := by
    rw [delta_eq,delta_zero,← intervalIntegral.integral_add_adjacent_intervals (μ := volume) ((cmomRate j).intervalIntegrable (-100) 100) ((cmomRate j).intervalIntegrable 100 t)]
    ring
  rw [hd]
  refine (abs_add_le _ _).trans ?_
  linarith [(abs_lt.mp (x_abs t)).2, x_ge0 100 (by norm_num)]
lemma short_early (t : ℝ) (ht : 100 ≤ t) : ccDist (jet (-100)) (jet t) < (↑(t+100) : EReal) := by
  let y := Δ 0 t
  let d (j : ℕ) := Δ j t-y
  let W := weight y (d 1) (d 2) (d 3)
  obtain ⟨h0,h1,h2,h3⟩ := weight_match y (d 1) (d 2) (d 3)
  have hh := path_bound (x (-100)) (x t) W (fun j => mom j (-100))
  simp only [mp_one] at hh
  change (∑ j, node j^0 * W j) = y at h0
  change (∑ j, node j^1 * W j) = y+d 1 at h1
  change (∑ j, node j^2 * W j) = y+d 2 at h2
  change (∑ j, node j^3 * W j) = y+d 3 at h3
  rw [h0,h1,h2,h3] at hh
  have he (j : ℕ) : mom j (-100) + Δ j t = mom j t := by unfold Δ; ring
  have he' (j : ℕ) : y + d j = Δ j t := by dsimp [d]; ring
  rw [he',he',he',he 0,he 1,he 2,he 3] at hh
  refine hh.trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
  have hw := abs_weight y (d 1) (d 2) (d 3) (delta_err t ht 1 (by norm_num)) (delta_err t ht 2 (by norm_num)) (delta_err t ht 3 (by norm_num))
  change (∑ j, |W j|) ≤ |y|+36 at hw
  have hH := abs_horiz (x (-100)) (x t) (x_abs (-100)).le (x_abs t).le
  have hy : |y| ≤ t-100 := by
    dsimp [y]
    rw [delta_zero]
    simpa using int_abs_bound c_b ht (C := 1) (fun s _ => b_le s)
  linarith

end OMA.JetProof

open OMA.JetProof OMA.S_arxiv_2109_13835 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2109_13835.main) := by
  intro hh
  have hs : cutTime jet (-100) ≤ ((200 : ℝ) : EReal) := by
    apply sSup_le
    rintro _ ⟨T,hT,he,rfl⟩
    apply EReal.coe_le_coe_iff.mpr
    by_contra! h
    have hbad := short_early (-100+T) (by linarith)
    rw [he, show (-100+T : ℝ)+100=T by ring] at hbad
    exact (lt_irrefl _) hbad
  have hr : ((201 : ℝ) : EReal) ≤ cutTime jet 10000 := by
    apply le_sSup
    exact ⟨201,by norm_num, by rw [show (10000+201 : ℝ) = 10201 by norm_num]; exact long_min,rfl⟩
  rw [← hh 3 (by norm_num) jet jet_geodesic (-100) 10000] at hr
  have h := EReal.coe_le_coe_iff.mp (hr.trans hs)
  norm_num at h
