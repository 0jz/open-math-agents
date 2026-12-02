import OMAStatements.S_mo_130207

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
universe u
namespace OMA

lemma tailExp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hm : Measurable Y)
    (h : ∀ s : ℝ, 0 < s → μ.real {ω | s < |Y ω|} ≤ Real.exp (1 - s)) :
    Integrable (fun ω => Real.exp (|Y ω| / 2)) μ ∧
    (∫ ω, Real.exp (|Y ω| / 2) ∂μ) ≤ 1 + Real.exp 1 := by
  let g : ℝ → ℝ := fun s => (1/2) * Real.exp (s / 2)
  have cg : Continuous g := by fun_prop
  have hg (x : ℝ) : ∫ s in 0..x, g s = Real.exp (x/2) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Real.exp (s/2))
      (fun s _ => ?_) (cg.intervalIntegrable 0 x)]
    · simp
    · have hd := ((hasDerivAt_id s).div_const 2).exp
      simpa only [g, id_eq, mul_comm] using hd
  have hc := lintegral_comp_eq_lintegral_meas_lt_mul (g := g) μ
    (ae_of_all μ fun ω => abs_nonneg (Y ω)) hm.abs.aemeasurable
    (fun t _ => cg.intervalIntegrable 0 t) (ae_of_all _ fun s => by dsimp [g]; positivity)
  simp_rw [hg] at hc
  let d : ℝ → ℝ := fun s => (Real.exp 1 / 2) * Real.exp ((-1/2) * s)
  have di : IntegrableOn d (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := (-1/2 : ℝ)) (by norm_num) 0).const_mul _
  have de : (∫ s in Ioi (0:ℝ), d s) = Real.exp 1 := by
    simp only [d, integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1/2:ℝ) < 0),
      mul_zero, Real.exp_zero]
    ring
  have hb : (∫⁻ ω, ENNReal.ofReal (Real.exp (|Y ω|/2) - 1) ∂μ) ≤ ENNReal.ofReal (Real.exp 1) := by
    rw [hc, ← de, ofReal_integral_eq_lintegral_ofReal di (ae_of_all _ fun s => by dsimp [d]; positivity)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hf : μ {ω | s < |Y ω|} ≤ ENNReal.ofReal (Real.exp (1-s)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (h s hs)
    calc
      _ ≤ ENNReal.ofReal (Real.exp (1-s)) * ENNReal.ofReal (g s) := by gcongr
      _ = ENNReal.ofReal (d s) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        congr 1
        dsimp [g, d]
        rw [show 1 - s = 1 + -s by ring, Real.exp_add]
        calc
          _ = (Real.exp 1 / 2) * (Real.exp (-s) * Real.exp (s/2)) := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hnn : 0 ≤ᵐ[μ] fun ω => Real.exp (|Y ω|/2) - 1 := ae_of_all _ fun ω =>
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hm' : Measurable (fun ω => Real.exp (|Y ω|/2) - 1) := by fun_prop
  have hi : Integrable (fun ω => Real.exp (|Y ω|/2) - 1) μ :=
    ⟨hm'.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [← integral_eq_lintegral_of_nonneg_ae hnn hm'.aestronglyMeasurable,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hb'
  have he : (fun ω => Real.exp (|Y ω|/2)) = (fun ω => Real.exp (|Y ω|/2) - 1 + 1) := by
    ext ω; ring
  rw [he]
  exact ⟨hi.add (integrable_const 1), by rw [integral_add hi (integrable_const 1)]; simp; linarith⟩

lemma powerExp (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k * Real.exp (x/4) ≤ ((k.factorial : ℝ) * 4 ^ k) * Real.exp (x/2) := by
  have h := Real.pow_div_factorial_le_exp (x/4) (by positivity) k
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
  calc
    _ ≤ (Real.exp (x/4) * (4 ^ k * (k.factorial : ℝ))) * Real.exp (x/4) :=
      mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    _ = _ := by rw [show x/2 = x/4 + x/4 by ring, Real.exp_add]; ring

lemma expQuad (x : ℝ) : Real.exp x ≤ 1 + x + x^2 * Real.exp (max x 0) := by
  by_cases h : |x| ≤ 1
  · have hd := (le_abs_self (Real.exp x - 1 - x)).trans (Real.abs_exp_sub_one_sub_id_le h)
    have he : 1 ≤ Real.exp (max x 0) := Real.one_le_exp (le_max_right _ _)
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr he)]
  · rcases lt_or_ge x 0 with hx | hx
    · rw [abs_of_neg hx] at h
      rw [max_eq_right hx.le, Real.exp_zero, mul_one]
      have hx' : x ≤ -1 := by linarith [lt_of_not_ge h]
      nlinarith [Real.exp_le_one_iff.mpr hx.le, mul_nonneg (neg_nonneg.mpr hx.le) (show 0 ≤ -x-1 by linarith)]
    · rw [abs_of_nonneg hx] at h
      rw [max_eq_left hx]
      have hx' : 1 ≤ x^2 := by nlinarith [lt_of_not_ge h]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx') (Real.exp_nonneg x)]

lemma clipAbs (m : ℕ) {A : ℝ} (hA : 0 ≤ A) (y : ℝ) :
    |min (y^m) (A^m)| ≤ |y|^m := by
  rw [abs_le]
  have h := neg_abs_le (y^m)
  rw [abs_pow] at h
  exact ⟨le_min h ((neg_nonpos.mpr (pow_nonneg (abs_nonneg _) _)).trans (pow_nonneg hA _)),
    (min_le_left _ _).trans (by rw [← abs_pow]; exact le_abs_self _)⟩

lemma clipLin (m : ℕ) (hm : 0 < m) {A : ℝ} (hA : 0 ≤ A) (y : ℝ) :
    min (y^m) (A^m) ≤ A^(m-1) * |y| := by
  have he : m - 1 + 1 = m := by omega
  by_cases hy : |y| ≤ A
  · calc
      _ ≤ |y|^m := (min_le_left _ _).trans (by rw [← abs_pow]; exact le_abs_self _)
      _ = |y|^(m-1) * |y| := by nth_rw 1 [← he]; rw [pow_succ]
      _ ≤ _ := by gcongr
  · calc
      _ ≤ A^m := min_le_right _ _
      _ = A^(m-1) * A := by nth_rw 1 [← he]; rw [pow_succ]
      _ ≤ _ := by gcongr; exact le_of_not_ge hy

noncomputable def tailC (m : ℕ) : ℝ := ((2*m).factorial : ℝ) * 4^(2*m) * (1 + Real.exp 1)

lemma clipMGF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y) (m : ℕ) (hm : 0 < m) (A l : ℝ) (hA : 0 ≤ A)
    (hl : 0 ≤ l) (hlA : l * A^(m-1) ≤ 1/4)
    (hi : Integrable (fun ω => Real.exp (|Y ω| / 2)) μ)
    (he : (∫ ω, Real.exp (|Y ω| / 2) ∂μ) ≤ 1 + Real.exp 1) :
    mgf (fun ω => min (Y ω ^ m) (A ^ m)) μ l ≤
      Real.exp (l * moment Y m μ + l^2 * tailC m) := by
  let Z : Ω → ℝ := fun ω => min (Y ω ^ m) (A ^ m)
  have hZ : Measurable Z := by dsimp [Z]; fun_prop
  have hInt : Integrable (fun ω => Y ω ^ m) μ ∧ Integrable Z μ := by
    have hh (ω : Ω) : |Y ω|^m ≤ ((m.factorial : ℝ) * 4^m) * Real.exp (|Y ω| / 2) := by
      refine le_trans ?_ (powerExp m (abs_nonneg (Y ω)))
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    have hI := hi.const_mul ((m.factorial : ℝ) * 4^m)
    exact ⟨hI.mono' (by fun_prop) (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs, abs_pow] using hh ω),
      hI.mono' hZ.aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact (clipAbs m hA (Y ω)).trans (hh ω))⟩
  have hp (ω : Ω) : Real.exp (l * Z ω) ≤
      1 + l * Z ω + l^2 * (((2*m).factorial : ℝ) * 4^(2*m)) * Real.exp (|Y ω| / 2) := by
    refine (expQuad (l * Z ω)).trans (add_le_add_right ?_ _)
    have h1 : max (l * Z ω) 0 ≤ |Y ω| / 4 := by
      refine max_le ?_ (by positivity)
      calc
        _ ≤ l * (A^(m-1) * |Y ω|) := mul_le_mul_of_nonneg_left (clipLin m hm hA _) hl
        _ = (l * A^(m-1)) * |Y ω| := by ring
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hlA (abs_nonneg (Y ω))]
    have h2 : (Z ω)^2 ≤ |Y ω|^(2*m) := by
      rw [mul_comm 2 m, pow_mul, ← sq_abs (Z ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (clipAbs m hA _) _
    simp only [mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (mul_le_mul h2 (Real.exp_le_exp.mpr h1) (Real.exp_nonneg _) (by positivity)).trans ?_
    simpa only [mul_assoc] using powerExp (2*m) (abs_nonneg (Y ω))
  have hC : Integrable (fun ω => l^2 * (((2*m).factorial : ℝ) * 4^(2*m)) * Real.exp (|Y ω| / 2)) μ := hi.const_mul _
  have hL : Integrable (fun ω => 1 + l * Z ω) μ := (integrable_const _).add (hInt.2.const_mul _)
  have hR : Integrable (fun ω => 1 + l * Z ω + l^2 * (((2*m).factorial : ℝ) * 4^(2*m)) * Real.exp (|Y ω| / 2)) μ := hL.add hC
  have hE : Integrable (fun ω => Real.exp (l * Z ω)) μ :=
    hR.mono' (by fun_prop) (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs, Real.abs_exp] using hp ω)
  have hEZ : (∫ ω, Z ω ∂μ) ≤ moment Y m μ :=
    integral_mono hInt.2 hInt.1 (fun ω => min_le_left _ _)
  change (∫ ω, Real.exp (l * Z ω) ∂μ) ≤ _
  apply (integral_mono hE hR hp).trans
  rw [integral_add hL hC, integral_add (integrable_const _) (hInt.2.const_mul l)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have hC' := mul_le_mul_of_nonneg_left he (show 0 ≤ l^2 * (((2*m).factorial : ℝ) * 4^(2*m)) by positivity)
  unfold tailC
  nlinarith [mul_le_mul_of_nonneg_left hEZ hl]

set_option maxHeartbeats 600000 in
theorem normTail (m : ℕ) (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {n : ℕ}, 0 < n → ∀ (Y : Fin n → Ω → ℝ),
      (∀ i, Measurable (Y i)) → iIndepFun Y μ →
      (∀ i (s : ℝ), 0 < s → μ.real {ω | s < |Y i ω|} ≤ Real.exp (1-s)) →
      ∀ q : ℝ, 0 < q →
      μ.real {ω | (∑ i, moment (Y i) m μ) + q^m < ∑ i, Y i ω ^ m} ≤
        2 * Real.exp (-c * min ((q^m)^2 / (n : ℝ)) q) := by
  classical
  let B : ℝ := 2 * (m : ℝ) + 2
  let C := tailC m
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C, tailC]; positivity
  let a : ℝ := min 1 (min (1/(2*C)) (1/(4 * B^(m-1))))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := min_le_left _ _
  have haC : a*C ≤ 1/2 := by
    have h : a ≤ 1 / (2*C) := (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ (show 0 < 2*C by positivity)).1 h
    nlinarith
  have haB : a * B^(m-1) ≤ 1/4 := by
    have h : a ≤ 1 / (4*B^(m-1)) := (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ (show 0 < 4*B^(m-1) by positivity)).1 h
    nlinarith
  refine ⟨a/2, by positivity, ?_⟩
  intro Ω _ μ _ n hn Y hY hind htail q hq
  let t : ℝ := q^m
  let r : ℝ := min (t^2 / (n : ℝ)) q
  have ht : 0 < t := by dsimp [t]; positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : 0 < r := by dsimp [r]; positivity
  have hrq : r ≤ q := min_le_right _ _
  have hrn : r * n ≤ t^2 := (le_div_iff₀ hn').1 (min_le_left _ _)
  change _ ≤ 2 * Real.exp (-(a/2)*r)
  by_cases hr1 : r ≤ 1
  · refine measureReal_le_one.trans ?_
    have h := mul_le_mul ha1 hr1 hr.le zero_le_one
    linarith [Real.add_one_le_exp (-(a/2)*r)]
  have hr1' : 1 ≤ r := le_of_not_ge hr1
  let A := B*q
  let l := a*r/t
  have hA : 0 < A := by dsimp [A]; positivity
  have hl : 0 < l := by dsimp [l]; positivity
  have hlt : l*t = a*r := by dsimp [l]; field_simp
  have hlA : l * A^(m-1) ≤ 1/4 := by
    have hqpow : q^(m-1)*q = t := by rw [← pow_succ]; congr 1; omega
    dsimp [l, A]
    rw [div_mul_eq_mul_div, mul_pow, div_le_iff₀ ht, ← hqpow]
    calc
      a*r*(B^(m-1)*q^(m-1)) = (a*B^(m-1))*q^(m-1)*r := by ring
      _ ≤ (1/4)*q^(m-1)*q := by gcongr
      _ = _ := by ring
  let Z : Fin n → Ω → ℝ := fun i ω => min (Y i ω ^ m) (A^m)
  have hZ : ∀ i, Measurable (Z i) := by intro i; dsimp [Z]; fun_prop
  have hiZ : iIndepFun Z μ :=
    hind.comp (fun _ (x : ℝ) => min (x^m) (A^m)) (by intro i; fun_prop)
  let S : Ω → ℝ := ∑ i, Z i
  have hS : Measurable S := by dsimp [S]; fun_prop
  let M : ℝ := ∑ i, moment (Y i) m μ
  let E : Set Ω := {ω | M+t ≤ S ω}
  let F : Set Ω := ⋃ i, {ω | A < |Y i ω|}
  have hsub : {ω | M + t < ∑ i, Y i ω ^ m} ⊆ E ∪ F := by
    intro ω hw
    by_cases hh : ∃ i, A < |Y i ω|
    · obtain ⟨i, hi⟩ := hh
      exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
    · have eqs : S ω = ∑ i, Y i ω ^ m := by
        dsimp [S]
        rw [Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        apply min_eq_left
        have hy : Y i ω ^ m ≤ |Y i ω|^m := by rw [← abs_pow]; exact le_abs_self _
        exact hy.trans (pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt (fun h => hh ⟨i,h⟩)) _)
      exact Or.inl (by change M+t ≤ S ω; rw [eqs]; exact le_of_lt hw)
  have hE : μ.real E ≤ Real.exp (-(a/2)*r) := by
    have hI : Integrable (fun ω => Real.exp (l * S ω)) μ := by
      apply integrable_exp_mul_of_le l ((n : ℝ)*A^m) hl.le hS.aemeasurable
      apply ae_of_all
      intro ω
      dsimp [S]
      rw [Finset.sum_apply]
      calc
        _ ≤ ∑ _ : Fin n, A^m := Finset.sum_le_sum fun i _ => min_le_right _ _
        _ = _ := by simp
    have hmg : mgf S μ l ≤ Real.exp (l*M + n*(l^2*C)) := by
      have eq : l*M + n*(l^2*C) = ∑ i : Fin n, (l * moment (Y i) m μ + l^2*C) := by
        simp [M, Finset.sum_add_distrib, Finset.mul_sum]
      change mgf (∑ i, Z i) μ l ≤ _
      rw [hiZ.mgf_sum hZ, eq, Real.exp_sum]
      refine Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => ?_)
      obtain ⟨hi, he⟩ := tailExp μ (Y i) (hY i) (htail i)
      exact clipMGF μ (Y i) (hY i) m hm A l hA.le hl.le hlA hi he
    calc
      _ ≤ Real.exp (-l*(M+t)) * mgf S μ l := measure_ge_le_exp_mul_mgf _ hl.le hI
      _ ≤ Real.exp (-l*(M+t)) * Real.exp (l*M + n*(l^2*C)) :=
        mul_le_mul_of_nonneg_left hmg (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h0 : (n : ℝ)*l ≤ a*t := by
          have hh : ((n : ℝ)*l)*t ≤ (a*t)*t := by
            rw [mul_assoc, hlt]
            nlinarith [mul_le_mul_of_nonneg_left hrn ha.le]
          exact le_of_mul_le_mul_right hh ht
        have h1 : (n : ℝ)*(l^2*C) ≤ (a/2)*r := by
          calc
            _ = ((n : ℝ)*l)*C*l := by ring
            _ ≤ (a*t)*C*l := by gcongr
            _ = (a*C)*(l*t) := by ring
            _ ≤ (1/2)*(l*t) := by gcongr
            _ = _ := by rw [hlt]; ring
        linarith [hlt]
  have hF : μ.real F ≤ Real.exp (-(a/2)*r) := by
    have hN : (n : ℝ) ≤ t^2 := (le_mul_of_one_le_left hn'.le hr1').trans hrn
    have heq : t^2 = q^(2*m) := by rw [show 2*m = m*2 by omega, pow_mul]
    have hN' : (n : ℝ) ≤ Real.exp (2*(m : ℝ)*q) := by
      calc
        _ ≤ q^(2*m) := by rwa [← heq]
        _ ≤ (Real.exp q)^(2*m) := pow_le_pow_left₀ hq.le (by linarith [Real.add_one_le_exp q]) _
        _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    calc
      _ ≤ ∑ i : Fin n, μ.real {ω | A < |Y i ω|} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin n, Real.exp (1-A) := Finset.sum_le_sum fun i _ => htail i A hA
      _ = n * Real.exp (1-A) := by simp
      _ ≤ Real.exp (2*(m : ℝ)*q) * Real.exp (1-A) := mul_le_mul_of_nonneg_right hN' (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp [A, B]
        have hq1 := hr1'.trans hrq
        nlinarith [mul_le_mul_of_nonneg_right ha1 hr.le]
  calc
    _ ≤ μ.real (E ∪ F) := measureReal_mono hsub
    _ ≤ μ.real E + μ.real F := measureReal_union_le _ _
    _ ≤ _ := by linarith

theorem scaledTail (m : ℕ) (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ), 0 < n → ∀ (Y : Fin n → Ω → ℝ) (L : ℝ), 0 < L →
      (∀ i, Measurable (Y i)) → iIndepFun Y μ →
      (∀ i (s : ℝ), 0 < s → μ.real {ω | s < |Y i ω|} ≤ Real.exp (1 - s / L)) →
      ∀ t : ℝ, 0 < t → μ.real {ω | (∑ i, moment (Y i) m μ) + t < ∑ i, Y i ω ^ m} ≤
      2 * Real.exp (-c * min (t^2 / ((n : ℝ)*L^(2*m))) (Real.rpow t (1 / (m : ℝ)) / L)) := by
  obtain ⟨c, hc, norm⟩ := normTail.{u} m hm
  refine ⟨c, hc, ?_⟩
  intro Ω _ μ _ n hn Y L hL hY hind h t ht
  let W : Fin n → Ω → ℝ := fun i ω => Y i ω / L
  let q := Real.rpow t (1 / (m : ℝ)) / L
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hq : 0 < q := by dsimp [q]; positivity
  have hWp : ∀ i, Measurable (W i) := by intro i; dsimp [W]; fun_prop
  have hWi : iIndepFun W μ := hind.comp (fun _ (x : ℝ) => x / L) (by intro i; fun_prop)
  have hWt (i : Fin n) (s : ℝ) (hs : 0 < s) :
      μ.real {ω | s < |W i ω|} ≤ Real.exp (1 - s) := by
    have e : {ω | s < |W i ω|} = {ω | s*L < |Y i ω|} := by
      ext ω
      change s < |Y i ω / L| ↔ s*L < |Y i ω|
      rw [abs_div, abs_of_pos hL, lt_div_iff₀ hL]
    rw [e]
    simpa [hL.ne'] using h i (s*L) (mul_pos hs hL)
  have hqpow : q^m = t/L^m := by
    dsimp [q]
    rw [div_pow, ← Real.rpow_mul_natCast ht.le, one_div, inv_mul_cancel₀ hm'.ne', Real.rpow_one]
  have hmoment (i : Fin n) : moment (W i) m μ = moment (Y i) m μ / L^m := by
    change (∫ ω, (Y i ω / L)^m ∂μ) = (∫ ω, Y i ω ^ m ∂μ) / L^m
    simp_rw [div_pow, div_eq_inv_mul, integral_const_mul]
  have hpow : (t/L^m)^2 / (n : ℝ) = t^2 / ((n : ℝ)*L^(2*m)) := by
    rw [div_pow, div_div, show 2*m = m*2 by omega, pow_mul, mul_comm ((L^m)^2)]
  have H := norm μ hn W hWp hWi hWt q hq
  rw [hqpow, hpow] at H
  have e : {ω | (∑ i, moment (Y i) m μ) + t < ∑ i, Y i ω ^ m} =
      {ω | (∑ i, moment (W i) m μ) + t/L^m < ∑ i, W i ω ^ m} := by
    ext ω
    change (∑ i, moment (Y i) m μ) + t < ∑ i, Y i ω ^ m ↔
      (∑ i, moment (W i) m μ) + t/L^m < ∑ i, (Y i ω / L)^m
    simp_rw [hmoment, div_pow, ← Finset.sum_div, ← add_div, div_lt_div_iff_of_pos_right (pow_pos hL _)]
  rw [e]
  exact H

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_130207.main := by
  constructor
  · obtain ⟨c, hc, bound⟩ := OMA.scaledTail 2 (by decide)
    refine ⟨c, hc, ?_⟩
    intro Ω _ μ _ n hn X K hK hX hi hid hmean hvar hT t ht
    let Y : Fin n → Ω → ℝ := fun i ω => X i ω ^ 2
    have hY : ∀ i, Measurable (Y i) := by intro i; dsimp [Y]; fun_prop
    have hiY : iIndepFun Y μ := hi.comp (fun _ (x : ℝ) => x^2) (by intro i; fun_prop)
    have hTY (i : Fin n) (s : ℝ) (hs : 0 < s) : μ.real {ω | s < |Y i ω|} ≤ Real.exp (1 - s / K^2) := by
      have e : {ω | s < |Y i ω|} = {ω | Real.sqrt s < |X i ω|} := by
        ext ω
        change s < |X i ω ^ 2| ↔ Real.sqrt s < |X i ω|
        rw [abs_pow]
        nth_rw 1 [← Real.sq_sqrt hs.le]
        exact pow_lt_pow_iff_left₀ (Real.sqrt_nonneg _) (abs_nonneg _) (by decide)
      rw [e]
      simpa only [Real.sq_sqrt hs.le] using hT i (Real.sqrt s) (Real.sqrt_pos.2 hs)
    have H := bound Ω μ n hn Y (K^2) (by positivity) hY hiY hTY t ht
    have he (i : Fin n) : moment (Y i) 2 μ = moment (X ⟨0,hn⟩) 4 μ := by
      change (∫ ω, (X i ω ^ 2)^2 ∂μ) = (∫ ω, X ⟨0,hn⟩ ω ^ 4 ∂μ)
      rw [show (fun ω => (X i ω ^ 2)^2) = (fun ω => X i ω ^ 4) by ext ω; ring]
      exact ((hid i ⟨0,hn⟩).comp (u := fun x : ℝ => x^4) (by fun_prop)).integral_eq
    have hs : Real.sqrt t = Real.rpow t (1 / (2:ℝ)) := by rw [Real.sqrt_eq_rpow]; norm_num
    rw [hs]
    simpa only [he, Y, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← pow_mul, show (2:ℕ)*2 = 4 by decide, show (2:ℕ)*4 = 8 by decide, Nat.cast_ofNat] using H
  · exact OMA.scaledTail
