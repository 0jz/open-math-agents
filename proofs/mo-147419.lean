import OMAStatements.S_mo_147419

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace OMA.GaussianWalk

open S_mo_147419

noncomputable def z (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩
noncomputable def law (v : NNReal) := (gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2))

instance (v : NNReal) : IsProbabilityMeasure (law v) := by
  unfold law
  infer_instance

lemma z_eq (p : ℝ × ℝ) : z p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [z, Complex.mul_re, Complex.mul_im]

lemma pair_integrable (v : NNReal) (a b : ℕ) : Integrable (fun p => star (z p) ^ a * z p ^ b) (law v) := by
  by_cases hab : a+b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb, law]
  unfold law
  let μ := gaussianReal 0 (v / 2)
  have hx : MemLp (fun p : ℝ × ℝ => p.1) (↑(a+b) : ℝ≥0∞) (μ.prod μ) := by
    exact (memLp_id_gaussianReal' _ (by simp)).comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
  have hy : MemLp (fun p : ℝ × ℝ => p.2) (↑(a+b) : ℝ≥0∞) (μ.prod μ) := by
    exact (memLp_id_gaussianReal' _ (by simp)).comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
  refine ((hx.norm.add hy.norm).integrable_norm_pow hab).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    simp_rw [z_eq]
    fun_prop
  · filter_upwards with p
    rw [norm_mul, norm_pow, norm_pow, norm_star, ← pow_add]
    change ‖z p‖ ^ (a+b) ≤ ‖‖p.1‖ + ‖p.2‖‖ ^ (a+b)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [z, Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im (z p)) _

lemma odd_pair_integral (v : NNReal) (a b : ℕ) (h : Odd (a + b)) :
    (∫ p, star (z p) ^ a * z p ^ b ∂law v) = 0 := by
  let e : ℝ × ℝ → ℝ × ℝ := Prod.map Neg.neg Neg.neg
  have hm : Measurable e := by dsimp [e, Prod.map]; fun_prop
  have he : (law v).map e = law v := by
    unfold law
    rw [← Measure.map_prod_map _ _ (by fun_prop : Measurable (Neg.neg : ℝ → ℝ)) (by fun_prop : Measurable (Neg.neg : ℝ → ℝ))]
    simp [gaussianReal_map_neg]
  let f := fun p => star (z p) ^ a * z p ^ b
  have hf : Continuous f := by dsimp [f]; simp_rw [z_eq]; fun_prop
  have hi := integral_map hm.aemeasurable hf.aestronglyMeasurable (μ := law v)
  rw [he] at hi
  have hneg (p : ℝ × ℝ) : z (e p) = -z p := by apply Complex.ext <;> rfl
  have hh (p : ℝ × ℝ) : f (e p) = - f p := by
    change star (z (e p)) ^ a * z (e p) ^ b = - (star (z p) ^ a * z p ^ b)
    rw [hneg, star_neg, neg_eq_neg_one_mul, neg_eq_neg_one_mul (z p), mul_pow, mul_pow]
    calc
      _ = (-1 : ℂ) ^ (a+b) * (star (z p) ^ a * z p ^ b) := by rw [pow_add]; ring
      _ = _ := by rw [h.neg_one_pow]; ring
  simp_rw [hh, integral_neg] at hi
  change (∫ p, f p ∂law v) = 0
  linear_combination hi / 2

lemma radial (b : ℝ) (hb : 0 < b) (k : ℕ) :
    (∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) ^ k * Real.exp (-b * (p.1 ^ 2 + p.2 ^ 2))) =
      Real.pi * (b⁻¹) ^ (k + 1) * (k.factorial : ℝ) := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  calc
    _ = ∫ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
        (p.1 ^ (2*k+1) * Real.exp (-b * p.1 ^ 2)) * (1 : ℝ) := by
      congr 1
      funext p
      simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
      have he : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        calc
          _ = p.1 ^ 2 * (Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2) := by ring
          _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
      rw [he, pow_add, pow_mul]
      ring
    _ = (∫ r : ℝ in Ioi 0, r ^ (2*k+1) * Real.exp (-b * r ^ 2)) *
        (∫ _ : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
      exact setIntegral_prod_mul (μ := volume) (ν := volume) (fun r => r ^ (2*k+1) * Real.exp (-b * r ^ 2)) (fun _ => 1) _ _
    _ = _ := by
      have hk : (0 : ℝ) ≤ k := by positivity
      have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (2*(k:ℝ)+1)) (b := b)
        (by norm_num) (by linarith) hb
      have eq₁ : (2 * (k:ℝ) + 1 + 1) / 2 = (k:ℝ) + 1 := by ring
      have eq₂ : -(2 * (k:ℝ) + 1 + 1) / 2 = -((k:ℝ) + 1) := by ring
      have eq₃ : 2 * (k:ℝ) + 1 = ((2*k+1 : ℕ) : ℝ) := by push_cast; rfl
      rw [eq₁, eq₂, eq₃, Real.rpow_neg hb.le, ← Real.inv_rpow hb.le, Real.Gamma_nat_eq_factorial] at h
      simp only [← Nat.cast_succ, Real.rpow_natCast, Real.rpow_two] at h
      rw [h]
      simp [measureReal_def, Real.pi_pos.le]
      ring

lemma density (v : NNReal) (hv : v ≠ 0) (f : ℝ × ℝ → ℝ) :
    ∫ p, f p ∂law v = ∫ p, (gaussianPDFReal 0 (v / 2) p.1 * gaussianPDFReal 0 (v / 2) p.2) * f p := by
  unfold law
  rw [gaussianReal_of_var_ne_zero 0 (by simpa using hv : v / 2 ≠ 0)]
  have hm : Measurable (gaussianPDF 0 (v / 2)) := by unfold gaussianPDF; fun_prop
  have hm' : Measurable (fun p : ℝ × ℝ => gaussianPDF 0 (v / 2) p.1 * gaussianPDF 0 (v / 2) p.2) :=
    (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  rw [prod_withDensity hm hm, integral_withDensity_eq_integral_toReal_smul hm'
      (ae_of_all _ (fun p => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top))]
  simp only [ENNReal.toReal_mul, toReal_gaussianPDF, smul_eq_mul]
  <;> rfl

lemma radial_moment (v : NNReal) (k : ℕ) :
    (∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) ^ k ∂law v) = (v : ℝ) ^ k * (k.factorial : ℝ) := by
  by_cases hv : v = 0
  · subst v
    simp only [law, zero_div, gaussianReal_zero_var, Measure.dirac_prod_dirac, integral_dirac]
    cases k <;> simp
  have vp : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv : 0 < v)
  rw [density v hv]
  have h (p : ℝ × ℝ) :
      gaussianPDFReal 0 (v / 2) p.1 * gaussianPDFReal 0 (v / 2) p.2 * (p.1 ^ 2 + p.2 ^ 2) ^ k =
        (Real.pi * (v : ℝ))⁻¹ * ((p.1 ^ 2 + p.2 ^ 2) ^ k * Real.exp (-(v : ℝ)⁻¹ * (p.1 ^ 2 + p.2 ^ 2))) := by
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_div, NNReal.coe_ofNat]
    rw [show 2 * Real.pi * ((v : ℝ) / 2) = Real.pi * (v : ℝ) by ring,
        show 2 * ((v : ℝ) / 2) = (v : ℝ) by ring]
    rw [mul_mul_mul_comm, ← Real.exp_add, ← pow_two, inv_pow, Real.sq_sqrt (by positivity)]
    have he : -p.1 ^ 2 / (v : ℝ) + -p.2 ^ 2 / (v : ℝ) = -(v : ℝ)⁻¹ * (p.1 ^ 2 + p.2 ^ 2) := by
      simp only [div_eq_mul_inv]
      ring
    rw [he]
    ring
  simp_rw [h]
  rw [integral_const_mul, radial _ (inv_pos.mpr vp), inv_inv, pow_succ]
  field_simp

lemma even_pair_integral (v : NNReal) (k : ℕ) :
    (∫ p, star (z p) ^ k * z p ^ k ∂law v) =
      (Complex.ofReal (v : ℝ)) ^ k * (k.factorial : ℂ) := by
  have h (p : ℝ × ℝ) : star (z p) ^ k * z p ^ k = Complex.ofReal ((p.1 ^ 2 + p.2 ^ 2) ^ k) := by
    rw [← mul_pow, Complex.ofReal_pow]
    congr 1
    apply Complex.ext
    · change p.1 * p.1 - (-p.2) * p.2 = p.1 ^ 2 + p.2 ^ 2
      ring
    · change p.1 * p.2 + (-p.2) * p.1 = 0
      ring
  simp_rw [h, integral_complex_ofReal, radial_moment, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]

lemma pow_walk {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℂ)
    (n : ℕ) (i j : V) :
    (M ^ n) i j = ∑ w : Fin (n + 1) → V,
      if w 0 = i ∧ w (Fin.last n) = j then
        ∏ r : Fin n, M (w r.castSucc) (w r.succ) else 0 := by
  induction n generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Fin.last_zero, Finset.univ_eq_empty, Finset.prod_empty]
    rw [Finset.sum_eq_single (fun _ => i)]
    · by_cases h : i = j <;> simp [h]
    · intro w _ hw
      have hh : w 0 ≠ i := by
        intro he
        apply hw
        funext r
        have : r = 0 := Fin.ext (by have := r.isLt; omega)
        simpa [this] using he
      simp [hh]
    · simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Finset.sum_mul]
    let e := Fin.snocEquiv (fun _ : Fin (n + 2) => V)
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset V))]
    apply Finset.sum_congr rfl
    intro w _
    simp only [e, Fin.snocEquiv_apply, Fin.snoc_apply_zero, Fin.snoc_last]
    simp_rw [Fin.prod_univ_castSucc]
    have hs (r : Fin n) : r.castSucc.succ = r.succ.castSucc := by ext; rfl
    have hl : (Fin.last n).succ = Fin.last (n + 1) := by ext; rfl
    simp only [hs, hl, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Finset.sum_eq_single (w (Fin.last n)), Finset.sum_eq_single j]
    · by_cases h : w 0 = i <;> simp [h]
    · intro a _ ha
      simp [ha]
    · simp
    · intro a _ ha
      simp [ha, eq_comm]
    · simp

lemma entry {d : ℕ} [NeZero d] (t : ZMod d → ℂ) (x : ZMod d → ℝ × ℝ) (a b : ZMod d) :
    ((gaussianDiagonal x).conjTranspose * Matrix.circulant t * gaussianDiagonal x) a b =
      t (a - b) * (star (z (x a)) * z (x b)) := by
  simp [gaussianDiagonal, z, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

def arrival {d n : ℕ} [NeZero d] (w : Fin (n + 1) → ZMod d) (a : ZMod d) :=
  (Finset.univ.filter (fun r : Fin n => w r.succ = a)).card

lemma count_end {d n : ℕ} [NeZero d] (w : Fin (n + 1) → ZMod d) (a : ZMod d) :
    departureCount w a + (if w (Fin.last n) = a then 1 else 0) =
      (if w 0 = a then 1 else 0) + arrival w a := by
  simp only [departureCount, arrival, Finset.card_filter]
  exact (Fin.sum_univ_castSucc (fun r => if w r = a then 1 else 0)).symm.trans
    (Fin.sum_univ_succ (fun r => if w r = a then 1 else 0))

noncomputable def weight {d n : ℕ} (t : ZMod d → ℂ) (w : Fin (n + 1) → ZMod d) :=
  ∏ r : Fin n, t (w r.castSucc - w r.succ)

noncomputable def mon {d n : ℕ} [NeZero d] (w : Fin (n + 1) → ZMod d) (x : ZMod d → ℝ × ℝ) :=
  ∏ a : ZMod d, star (z (x a)) ^ departureCount w a * z (x a) ^ arrival w a

lemma prod_count {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (g : B → ℂ) :
    (∏ a, g (f a)) = ∏ b : B, g b ^ ((Finset.univ.filter (fun a => f a = b)).card) := by
  change (∏ a, (g ∘ f) a) = _
  rw [← Finset.prod_fiberwise Finset.univ f (g ∘ f)]
  apply Finset.prod_congr rfl
  intro b _
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro a ha
  simp only [Function.comp_apply, (Finset.mem_filter.mp ha).2]

lemma chain {d n : ℕ} [NeZero d] (t : ZMod d → ℂ) (w : Fin (n + 1) → ZMod d) (x : ZMod d → ℝ × ℝ) :
    (∏ r : Fin n, ((gaussianDiagonal x).conjTranspose * Matrix.circulant t * gaussianDiagonal x)
      (w r.castSucc) (w r.succ)) = weight t w * mon w x := by
  simp_rw [entry, Finset.prod_mul_distrib, weight, mon]
  congr 1
  rw [prod_count (fun r : Fin n => w r.castSucc) (fun a => star (z (x a))),
      prod_count (fun r : Fin n => w r.succ) (fun a => z (x a)), Finset.prod_mul_distrib]
  rfl

noncomputable def fac {d n : ℕ} [NeZero d] (w : Fin (n + 1) → ZMod d) : ℂ :=
  ∏ a : ZMod d, ((departureCount w a).factorial : ℂ)

lemma small_integral {d n : ℕ} [NeZero d] (v : NNReal) (w : Fin (n + 1) → ZMod d) :
    ∫ x, mon w x ∂gaussianPairLaw d v =
    if w 0 = w (Fin.last n) then (Complex.ofReal (v : ℝ)) ^ n * fac w else 0 := by
  change (∫ x, ∏ a : ZMod d, star (z (x a)) ^ departureCount w a * z (x a) ^ arrival w a
    ∂Measure.pi (fun _ : ZMod d => law v)) = _
  rw [integral_fintype_prod_eq_prod (fun a p => star (z p) ^ departureCount w a * z p ^ arrival w a)]
  by_cases h : w 0 = w (Fin.last n)
  · have hh (a : ZMod d) : arrival w a = departureCount w a := by
      have he := count_end w a
      rw [h] at he
      omega
    simp only [h, if_true, hh, even_pair_integral, Finset.prod_mul_distrib, fac]
    have hs : ∑ a : ZMod d, departureCount w a = n := by
      unfold departureCount
      simpa using (Finset.card_eq_sum_card_fiberwise (f := fun r : Fin n => w r.castSucc)
        (s := Finset.univ) (t := Finset.univ) (by simp)).symm
    rw [Finset.prod_pow_eq_pow_sum, hs]
  · rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ (w 0))
    apply odd_pair_integral
    have he := count_end w (w 0)
    simp [Ne.symm h] at he
    exact ⟨arrival w (w 0), by omega⟩

lemma mon_integrable {d n : ℕ} [NeZero d] (v : NNReal) (w : Fin (n + 1) → ZMod d) :
    Integrable (mon w) (gaussianPairLaw d v) :=
  Integrable.fintype_prod (fun a => pair_integrable v (departureCount w a) (arrival w a))

lemma shift_sum {d n : ℕ} [NeZero d] (t : ZMod d → ℂ) (i : ZMod d) :
    (∑ w : Fin (n + 1) → ZMod d, if w 0 = i ∧ w (Fin.last n) = i then weight t w * fac w else 0) =
    ∑ w : Fin (n + 1) → ZMod d, if w 0 = 0 ∧ w (Fin.last n) = 0 then weight t w * fac w else 0 := by
  refine Fintype.sum_equiv (Equiv.piCongrRight (fun _ => Equiv.subRight i)) _ _ ?_
  intro w
  change (if w 0 = i ∧ w (Fin.last n) = i then weight t w * fac w else 0) =
    (if w 0 - i = 0 ∧ w (Fin.last n) - i = 0 then weight t (fun r => w r - i) * fac (fun r => w r - i) else 0)
  simp only [sub_eq_zero, weight, sub_sub_sub_cancel_right]
  have hf : fac (fun r => w r - i) = fac w := by
    unfold fac
    refine Fintype.prod_equiv (Equiv.addRight i) _ _ ?_
    intro a
    simp only [Equiv.coe_addRight, departureCount, sub_eq_iff_eq_add]
    rfl
  rw [hf]

end OMA.GaussianWalk

open OMA.S_mo_147419 OMA.GaussianWalk

theorem OMA.solution : type_of% @OMA.S_mo_147419.main := by
  intro d hd t v n i j
  change (∫ x : ZMod d → ℝ × ℝ,
    (((gaussianDiagonal x).conjTranspose * Matrix.circulant t * gaussianDiagonal x) ^ n) i j ∂gaussianPairLaw d v) = _
  have pw (x : ZMod d → ℝ × ℝ) :
      (((gaussianDiagonal x).conjTranspose * Matrix.circulant t * gaussianDiagonal x) ^ n) i j =
      ∑ w : Fin (n + 1) → ZMod d, if w 0 = i ∧ w (Fin.last n) = j then weight t w * mon w x else 0 := by
    simp_rw [pow_walk, chain]
  simp_rw [pw]
  rw [integral_finsetSum]
  · have he (w : Fin (n + 1) → ZMod d) :
        (∫ x, (if w 0 = i ∧ w (Fin.last n) = j then weight t w * mon w x else 0) ∂gaussianPairLaw d v) =
        if w 0 = i ∧ w (Fin.last n) = j then
          weight t w * (if w 0 = w (Fin.last n) then (Complex.ofReal (v : ℝ)) ^ n * fac w else 0)
        else 0 := by
      by_cases h : w 0 = i ∧ w (Fin.last n) = j
      · simp only [if_pos h]
        rw [integral_const_mul, small_integral]
      · simp only [if_neg h, integral_zero]
    simp_rw [he]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      have hdft : (ZMod.dft (N := d) (E := ℂ)).symm (ZMod.dft (N := d) (E := ℂ) t) = t :=
        (ZMod.dft (N := d) (E := ℂ)).symm_apply_apply t
      unfold spectralMoment
      simp only [hdft, Finset.sum_filter]
      change _ = (Complex.ofReal (v : ℝ)) ^ n * ∑ w : Fin (n + 1) → ZMod d,
        if w 0 = 0 ∧ w (Fin.last n) = 0 then weight t w * fac w else 0
      rw [← shift_sum t i, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : w 0 = i ∧ w (Fin.last n) = i
      · simp only [if_pos hw, if_pos (hw.1.trans hw.2.symm)]
        ring
      · simp [hw]
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro w _
      split_ifs with hw hw'
      · exact (hij (hw.1.symm.trans (hw'.trans hw.2))).elim
      · simp
      · rfl
  · intro w _
    split_ifs
    · exact (mon_integrable v w).const_mul _
    · exact integrable_zero _ _ _