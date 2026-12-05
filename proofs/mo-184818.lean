import OMAStatements.S_mo_184818

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_184818
open scoped ENNReal NNReal Topology ContDiff

namespace OMA.RandomNormal

lemma varNZ {b : ℝ} (hb : b ≠ 0) : (b ^ 2).toNNReal ≠ 0 := by
  exact ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero hb))

lemma affine (m c : ℝ) : (gaussianReal 0 1).map (fun z => m + c * z) =
    gaussianReal m (c ^ 2).toNNReal := by
  rw [show (fun z : ℝ => m + c * z) = (m + ·) ∘ (c * ·) by rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp only [mul_zero, zero_add, mul_one]
  congr 1
  exact NNReal.eq (by simp [Real.coe_toNNReal _ (sq_nonneg c)])

lemma pdfMeas {D : Type} [MeasurableSpace D] (m s x : D → ℝ) (hm : Measurable m) (hs : Measurable s)
    (hx : Measurable x) : Measurable (fun p => gaussianPDF (m p) ((s p)^2).toNNReal (x p)) := by
  exact measurable_uncurry_gaussianPDF.comp (by fun_prop : Measurable (fun p => (m p, ((s p)^2).toNNReal, x p)))

lemma density (μ σ a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    marginalLaw μ σ a b = (volume : Measure ℝ).withDensity (proposedPDF μ σ a b) := by
  ext T hT
  let f : ℝ → ℝ≥0∞ := T.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hT
  let M := gaussianReal μ (a^2).toNNReal
  let S := gaussianReal σ (b^2).toNNReal
  let Z := gaussianReal 0 1
  let K (m s x : ℝ) := gaussianPDF m (s^2).toNNReal x * f x
  have hK {D : Type} [MeasurableSpace D] (m s x : D → ℝ)
      (hm : Measurable m) (hs : Measurable s) (hx : Measurable x) :
      Measurable (fun p => K (m p) (s p) (x p)) := (pdfMeas _ _ _ hm hs hx).mul (hf.comp hx)
  have h0 : ∀ᵐ s ∂S, s ≠ 0 := by
    have : NullSingletonClass S := nullSingletonClass_gaussianReal (varNZ hb.ne')
    exact ae_iff.mpr (by simp)
  have hF : Measurable (fun p : ℝ × ℝ × ℝ => f (p.1 + |p.2.1| * p.2.2)) := hf.comp (by fun_prop)
  rw [← lintegral_indicator_one hT]
  change (∫⁻ x, f x ∂(marginalLaw μ σ a b)) = _
  rw [marginalLaw, lintegral_map hf (by fun_prop)]
  rw [lintegral_prod _ hF.aemeasurable]
  change (∫⁻ m, (∫⁻ p, f (m + |p.1| * p.2) ∂(S.prod Z)) ∂M) = _
  calc
    _ = ∫⁻ m, (∫⁻ s, (∫⁻ x, K m s x) ∂S) ∂M := by
      apply lintegral_congr
      intro m
      have hfm : Measurable (fun p : ℝ × ℝ => f (m + |p.1| * p.2)) := hf.comp (by fun_prop)
      rw [lintegral_prod _ hfm.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [h0] with s hs
      rw [← lintegral_map (g := fun z => m + |s| * z) hf (by fun_prop), affine, sq_abs,
        gaussianReal_of_var_ne_zero _ (varNZ hs), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
      rfl
    _ = ∫⁻ x, ∫⁻ m, (∫⁻ s, K m s x ∂S) ∂M := by
      calc
        _ = ∫⁻ m, (∫⁻ x, ∫⁻ s, K m s x ∂S) ∂M := by
          apply lintegral_congr
          intro m
          apply lintegral_lintegral_swap
          exact (hK (D := ℝ × ℝ) (fun _ => m) Prod.fst Prod.snd measurable_const measurable_fst measurable_snd).aemeasurable
        _ = _ := by
          apply lintegral_lintegral_swap
          have h : Measurable (fun p : ℝ × ℝ => ∫⁻ s, K p.1 s p.2 ∂S) :=
            (hK (fun p : (ℝ × ℝ) × ℝ => p.1.1) Prod.snd (fun p : (ℝ × ℝ) × ℝ => p.1.2)
              (by fun_prop) measurable_snd (by fun_prop)).lintegral_prod_right'
          exact h.aemeasurable
    _ = _ := by
      rw [withDensity_apply _ hT, ← lintegral_indicator hT]
      apply lintegral_congr
      intro x
      have h1 : Measurable (fun m => ∫⁻ s, K m s x ∂S) :=
        (hK (D := ℝ × ℝ) Prod.fst Prod.snd (fun _ => x) measurable_fst measurable_snd measurable_const).lintegral_prod_right'
      rw [show M = volume.withDensity (gaussianPDF μ (a^2).toNNReal) from gaussianReal_of_var_ne_zero _ (varNZ ha.ne'),
        lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) h1]
      have h2 (m : ℝ) : (∫⁻ s, K m s x ∂S) = ∫⁻ s, gaussianPDF σ (b^2).toNNReal s * K m s x := by
        rw [show S = volume.withDensity (gaussianPDF σ (b^2).toNNReal) from gaussianReal_of_var_ne_zero _ (varNZ hb.ne')]
        have hsK : Measurable (fun s => K m s x) :=
          hK (fun _ => m) id (fun _ => x) measurable_const measurable_id measurable_const
        exact lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF _ _) hsK
      simp_rw [Pi.mul_apply, h2]
      by_cases hx : x ∈ T
      · simp only [f, Set.indicator_of_mem hx, K, mul_one, proposedPDF]
        apply lintegral_congr
        intro m
        have hm : Measurable (fun s => gaussianPDF σ (b^2).toNNReal s * gaussianPDF m (s^2).toNNReal x) :=
          (measurable_gaussianPDF σ (b^2).toNNReal).mul
            (pdfMeas (fun _ : ℝ => m) id (fun _ => x) measurable_const measurable_id measurable_const)
        rw [← lintegral_const_mul _ hm]
        apply lintegral_congr
        intro s
        ac_rfl
      · simp [f, Set.indicator_of_notMem hx, K]

lemma dropAbs (S : Measure ℝ) :
    (S.prod (gaussianReal 0 1)).map (fun p => |p.1| * p.2) =
      (S.prod (gaussianReal 0 1)).map (fun p => p.1 * p.2) := by
  have h₁ : Measurable (fun p : ℝ × ℝ => |p.1| * p.2) := by fun_prop
  have h₂ : Measurable (fun p : ℝ × ℝ => p.1 * p.2) := by fun_prop
  ext T hT
  rw [Measure.map_apply h₁ hT, Measure.map_apply h₂ hT,
    Measure.prod_apply (h₁ hT), Measure.prod_apply (h₂ hT)]
  apply lintegral_congr
  intro s
  change gaussianReal 0 1 ((fun z => |s| * z) ⁻¹' T) = gaussianReal 0 1 ((fun z => s * z) ⁻¹' T)
  have hh (c : ℝ) : (gaussianReal 0 1).map (fun z => c * z) = gaussianReal 0 (c^2).toNNReal := by simpa using affine 0 c
  rw [← Measure.map_apply (by fun_prop) hT, ← Measure.map_apply (by fun_prop) hT, hh, hh, sq_abs]

lemma convMap (M S : Measure ℝ) [SFinite M] [SFinite S] (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
    M.conv ((S.prod (gaussianReal 0 1)).map f) =
    Measure.map (fun p : ℝ × ℝ × ℝ => p.1 + f p.2) (M.prod (S.prod (gaussianReal 0 1))) := by
  conv_lhs => rw [Measure.conv, ← Measure.map_id (μ := M), Measure.map_prod_map _ _ measurable_id hf,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma signedLaw (μ σ a b : ℝ) : marginalLaw μ σ a b =
    Measure.map (fun p : ℝ × ℝ × ℝ => p.1 + p.2.1 * p.2.2)
      ((gaussianReal μ (a^2).toNNReal).prod ((gaussianReal σ (b^2).toNNReal).prod (gaussianReal 0 1))) := by
  unfold marginalLaw
  rw [← convMap _ _ (fun p => |p.1| * p.2) (by fun_prop), dropAbs, convMap _ _ _ (by fun_prop)]

lemma convInner (σ b : ℝ) (hb : 0 < b) :
    ((gaussianReal σ (b^2).toNNReal).prod (gaussianReal 0 1)).map (fun p => p.1 * p.2) =
      Measure.map (fun p : ℝ × ℝ => b / 2 * (p.1 - p.2))
        ((noncentralChiSquareOne (σ / (Real.sqrt 2 * b))).prod (noncentralChiSquareOne (σ / (Real.sqrt 2 * b)))) := by
  let Z := gaussianReal 0 1
  let R := ContinuousLinearMap.rotation (-(Real.pi / 4)) (E := ℝ)
  have hR : (Z.prod Z).map R = Z.prod Z := by
    apply IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero
    intro L
    simp [Z]
  have hswap : (Z.prod Z).map Prod.swap = Z.prod Z := Measure.prod_swap
  change ((gaussianReal σ (b^2).toNNReal).prod Z).map _ = _
  conv_lhs => rw [← affine σ b, ← Measure.map_id (μ := Z), Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    Measure.map_map (by fun_prop) (by fun_prop)]
  unfold noncentralChiSquareOne
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  conv_lhs => rw [← hswap, Measure.map_map (by fun_prop) (by fun_prop), ← hR, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  let r := Real.sqrt 2
  change (σ + b * (R p).2) * (R p).1 = b / 2 * ((p.1 + σ / (r * b)) ^ 2 - (p.2 + σ / (r * b)) ^ 2)
  simp only [R, ContinuousLinearMap.rotation_apply, Real.cos_neg, Real.sin_neg, neg_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four, smul_eq_mul, ← show r = Real.sqrt 2 from rfl]
  have hs : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : r ≠ 0 := by dsimp [r]; positivity
  have hh : σ / (r*b) = r*σ/(2*b) := by
    apply (div_eq_div_iff (mul_ne_zero hn hb.ne') (mul_ne_zero (by norm_num) hb.ne')).mpr
    linear_combination -σ*b*hs
  rw [hh]
  field_simp
  ring_nf
  simp [hs]
  ring

noncomputable def g (t : ℝ) : ℝ := Real.exp (t ^ 2 / 2)

lemma gSmooth : ContDiff ℝ ω g := by unfold g; fun_prop

lemma gDeriv : deriv g = fun t => t * g t := by
  ext t
  unfold g
  rw [_root_.deriv_exp (by fun_prop)]
  simp [deriv_div_const, deriv_fun_pow (by fun_prop : DifferentiableAt ℝ (fun x : ℝ => x) t)]
  ring

lemma recG (n : ℕ) : iteratedDeriv (n+2) g = fun t =>
    t * iteratedDeriv (n+1) g t + ((n+1 : ℕ) : ℝ) * iteratedDeriv n g t := by
  have hd (k : ℕ) (x : ℝ) : DifferentiableAt ℝ (iteratedDeriv k g) x := by
    exact (gSmooth.differentiable_iteratedDeriv k (by simp)).differentiableAt
  have hdg (x : ℝ) : DifferentiableAt ℝ g x := gSmooth.differentiable (by simp) |>.differentiableAt
  have hs (k : ℕ) (x : ℝ) : deriv (iteratedDeriv k g) x = iteratedDeriv (k+1) g x := by rw [iteratedDeriv_succ]
  induction n with
  | zero =>
    ext t
    rw [← hs, iteratedDeriv_one, gDeriv, deriv_fun_mul (by fun_prop) (hdg t)]
    simp [gDeriv, add_comm]
  | succ n ih =>
    ext t
    rw [iteratedDeriv_succ, ih, deriv_fun_add, deriv_fun_mul (by fun_prop) (hd _ _),
      deriv_const_mul _ (hd _ _), hs, hs]
    · rw [← ih]
      simp only [deriv_id'', one_mul, Nat.cast_add, Nat.cast_one]
      ring
    · exact differentiableAt_id.mul (hd _ _)
    · exact (hd _ _).const_mul _

lemma standard (n : ℕ) : (∫ x, x ^ n ∂gaussianReal 0 1) = standardNormalMomentFormula n := by
  have hmom (k : ℕ) : iteratedDeriv k g 0 = (∫ x, x ^ k ∂gaussianReal 0 1) := by
    have hg : mgf id (gaussianReal 0 1) = g := by simp [mgf_id_gaussianReal]; rfl
    rw [← hg, iteratedDeriv_mgf_zero (by simp)]
    rfl
  rw [← hmom]
  induction n using Nat.twoStepInduction with
  | zero => norm_num [standardNormalMomentFormula, g, Nat.doubleFactorial]
  | one => norm_num [standardNormalMomentFormula, iteratedDeriv_one, gDeriv]
  | more n hn _ =>
    rw [recG]
    simp only [zero_mul, zero_add, hn, standardNormalMomentFormula]
    have hm : (n + 2) % 2 = n % 2 := by omega
    rw [hm]
    split_ifs with h
    · cases n with
      | zero => norm_num [Nat.doubleFactorial]
      | succ k =>
        cases k with
        | zero => omega
        | succ k =>
          try simp only [Nat.succ_eq_add_one]
          simp only [show k + 1 + 1 + 2 - 1 = (k+1)+2 by omega,
            show k + 1 + 1 - 1 = k+1 by omega, Nat.doubleFactorial_add_two, Nat.cast_mul]
    · ring

lemma powers (m : ℝ) (v : ℝ≥0) (n : ℕ) : Integrable (fun x => x ^ n) (gaussianReal m v) := by
  cases n with
  | zero => simp
  | succ n =>
    have hn : (n + 1 : ℕ) ≠ 0 := by omega
    have hp : MemLp id (↑(n + 1 : ℕ) : ℝ≥0∞) (gaussianReal m v) :=
      memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top _)
    refine (hp.integrable_norm_pow hn).mono' (by fun_prop) ?_
    exact ae_of_all _ (fun x => by simp [norm_pow])

lemma expand {D : Type*} [MeasurableSpace D] (P : Measure D) (f g : D → ℝ) (n : ℕ)
    (hi : ∀ k, Integrable (fun x => f x ^ (n-k) * g x ^ k) P) :
    Integrable (fun x => (f x + g x) ^ n) P ∧
    (∫ x, (f x + g x) ^ n ∂P) = ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) *
      ∫ x, f x ^ (n-k) * g x ^ k ∂P := by
  have h : (fun x => (f x + g x) ^ n) = fun x => ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * (f x ^ (n-k) * g x ^ k) := by
    funext x
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro k hk
    ac_rfl
  have hd (k : ℕ) : Integrable (fun x => (n.choose k : ℝ) * (f x ^ (n-k) * g x ^ k)) P := (hi k).const_mul _
  rw [h]
  refine ⟨integrable_finsetSum _ (fun k _ => hd k), ?_⟩
  rw [integral_finsetSum _ (fun k _ => hd k)]
  simp_rw [integral_const_mul]

lemma normalMom (m c : ℝ) (n : ℕ) :
    (∫ x, x ^ n ∂gaussianReal m (c^2).toNNReal) = normalMomentFormula m c n := by
  rw [← affine, integral_map (by fun_prop) (by fun_prop), normalMomentFormula]
  let Z := gaussianReal 0 1
  have hi (k : ℕ) : Integrable (fun z : ℝ => m ^ (n-k) * (c * z)^k) Z := by
    simp_rw [mul_pow, ← mul_assoc]
    exact (powers 0 1 k).const_mul _
  rw [(expand Z (fun _ => m) (fun z => c*z) n hi).2]
  apply Finset.sum_congr rfl
  intro k hk
  simp_rw [mul_pow, ← mul_assoc, integral_const_mul]
  rw [standard]
  ring

noncomputable def raw (μ σ a b : ℝ) (n : ℕ) := ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) *
        normalMomentFormula μ a (n-k) * normalMomentFormula σ b k * standardNormalMomentFormula k

lemma moments (μ σ a b : ℝ) (n : ℕ) : Integrable (fun x => x ^ n) (marginalLaw μ σ a b) ∧
      moment id n (marginalLaw μ σ a b) = raw μ σ a b n := by
  let M := gaussianReal μ (a^2).toNNReal
  let S := gaussianReal σ (b^2).toNNReal
  let Z := gaussianReal 0 1
  let F : ℝ × ℝ × ℝ → ℝ := fun p => p.1 + p.2.1 * p.2.2
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hn : Measurable (fun x : ℝ => x ^ n) := by fun_prop
  rw [signedLaw]
  change Integrable (fun x => x ^ n) ((M.prod (S.prod Z)).map F) ∧ _
  have hi (k : ℕ) : Integrable (fun (p : ℝ × ℝ × ℝ) => p.1^(n-k) * (p.2.1*p.2.2)^k)
      (M.prod (S.prod Z)) := by
    simp_rw [mul_pow]
    exact (powers μ _ (n-k)).mul_prod ((powers σ _ k).mul_prod (powers 0 1 k))
  have he := expand (M.prod (S.prod Z)) Prod.fst (fun p => p.2.1*p.2.2) n hi
  refine ⟨(integrable_map_measure hn.aestronglyMeasurable hF.aemeasurable).mpr he.1, ?_⟩
  change (∫ x, x ^ n ∂((M.prod (S.prod Z)).map F)) = raw μ σ a b n
  rw [integral_map hF.aemeasurable (by fun_prop), he.2, raw]
  apply Finset.sum_congr rfl
  intro k hk
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun x : ℝ => x ^ (n-k)) (fun p : ℝ × ℝ => p.1^k * p.2^k),
    integral_prod_mul (fun x : ℝ => x^k) (fun x : ℝ => x^k)]
  dsimp only [M, S, Z]
  rw [normalMom, normalMom, standard]
  ring

noncomputable def center (M : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n+1),
    (n.choose k : ℝ) * (-M 1)^(n-k) * M k

noncomputable def K4 (M : ℕ → ℝ) := (center M 4 - 3 * (center M 2)^2) / 6
noncomputable def K6 (M : ℕ → ℝ) := (center M 6 - 15 * center M 4 * center M 2 + 30 * (center M 2)^3) / 120

set_option maxHeartbeats 4000000 in
lemma centeredParams (μ σ a b : ℝ) :
    let M := raw μ σ a b
    center M 2 = a^2 + σ^2 + b^2 ∧ K4 M = b^4 + 2 * σ^2 * b^2 ∧
      K6 M = b^6 + 3*σ^2*b^4 := by
  dsimp only
  unfold K4 K6
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [center, raw, normalMomentFormula, standardNormalMomentFormula, Finset.sum_range_succ, Nat.doubleFactorial, Nat.choose] <;> ring

lemma continuousCenter (k : ℕ) : Continuous (fun M : ℕ → ℝ => center M k) := by
  unfold center
  exact continuous_finsetSum _ (fun j _ => by fun_prop)

noncomputable def invB (A B : ℝ) : ℝ :=
  2 * Real.sqrt A * Real.sin (Real.arcsin (B / (Real.sqrt A)^3) / 3)

lemma invB_eq (σ b : ℝ) (hb : 0 < b) : invB (b^4 + 2*σ^2*b^2) (b^6 + 3*σ^2*b^4) = b^2 := by
  let A := b^4+2*σ^2*b^2
  let B := b^6+3*σ^2*b^4
  let r := Real.sqrt A
  have hA : 0 < A := by dsimp [A]; positivity
  have hr : 0 < r := Real.sqrt_pos.mpr hA
  have hr2 : r^2 = A := Real.sq_sqrt hA.le
  have hbr : b^2 ≤ r := by
    apply (sq_le_sq₀ (sq_nonneg b) hr.le).mp
    rw [hr2, show (b^2)^2 = b^4 by ring]
    exact le_add_of_nonneg_right (by positivity)
  let u := b^2 / (2*r)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u ≤ 1/2 := by
    dsimp [u]
    apply (div_le_iff₀ (by positivity : 0 < 2*r)).mpr
    linarith
  let θ := Real.arcsin u
  have hθ : 0 ≤ θ := Real.arcsin_nonneg.mpr hu
  have hθ' : θ ≤ Real.pi / 6 := by
    have h := Real.arcsin_le_arcsin hu'
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] at h
    · exact h
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  have hs : Real.sin θ = u := Real.sin_arcsin (by linarith) (by linarith)
  have h3 : Real.sin (3*θ) = B/r^3 := by
    rw [Real.sin_three_mul, hs]
    dsimp [u]
    calc
      _ = (3*b^2*r^2 - b^6)/(2*r^3) := by field_simp [hr.ne']; ring
      _ = _ := by rw [hr2]; dsimp [A,B]; ring
  have ha : Real.arcsin (B/r^3) = 3*θ := by
    rw [← h3, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  change 2*r * Real.sin (Real.arcsin (B/r^3) / 3) = b^2
  rw [ha, show 3*θ/3 = θ by ring, hs]
  dsimp [u]
  field_simp [hr.ne']

lemma consistentEmpirical (L : Measure ℝ) (hi : ∀ k : ℕ, Integrable (fun x => x^k) L)
    (P : Measure (ℕ → ℝ)) [IsProbabilityMeasure P]
    (hI : iIndepFun (fun (i : ℕ) (xs : ℕ → ℝ) => xs i) P)
    (hD : ∀ i : ℕ, P.map (fun xs => xs i) = L) :
    ∀ᵐ xs ∂P, ∀ k : ℕ, Tendsto
      (fun n : ℕ => (∑ i : Fin n, xs i ^ k) / (n : ℝ)) atTop (𝓝 (∫ x : ℝ, x^k ∂L)) := by
  rw [ae_all_iff]
  intro k
  let X (i : ℕ) (xs : ℕ → ℝ) := xs i ^ k
  have heval (i : ℕ) : Measurable (fun xs : ℕ → ℝ => xs i) := by fun_prop
  have hpow : Measurable (fun x : ℝ => x ^ k) := by fun_prop
  have hX (i : ℕ) : Measurable (X i) := hpow.comp (heval i)
  have hmap (i : ℕ) : P.map (X i) = L.map (fun x => x ^ k) := by
    rw [← hD i, Measure.map_map hpow (heval i)]
    rfl
  have h0 : Integrable (X 0) P := by
    have h := hi k
    rw [← hD 0, integrable_map_measure hpow.aestronglyMeasurable (heval 0).aemeasurable] at h
    exact h
  have hE : (∫ xs, X 0 xs ∂P) = ∫ x, x ^ k ∂L := by
    rw [← hD 0, integral_map (heval 0).aemeasurable hpow.aestronglyMeasurable]
  have hd (i : ℕ) : IdentDistrib (X i) (X 0) P P := ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [hmap i, hmap 0]⟩
  have hInd : iIndepFun X P := hI.comp (fun _ x => x ^ k) (fun _ => hpow)
  have hh := strong_law_ae_real X h0 (fun _ _ hij => hInd.indepFun hij) hd
  rw [hE] at hh
  filter_upwards [hh] with xs hxs
  have he (n : ℕ) : (∑ i : Fin n, xs i ^ k) = ∑ i ∈ Finset.range n, xs i ^ k :=
    Fin.sum_univ_eq_sum_range (fun i => xs i ^ k) n
  simp_rw [he]
  exact hxs

noncomputable def emp (n : ℕ) (xs : Fin n → ℝ) (k : ℕ) : ℝ :=
  (∑ i : Fin n, xs i ^ k) / (n : ℝ)

noncomputable def getParams (M : ℕ → ℝ) : ℝ × ℝ :=
  let v := invB (K4 M) (K6 M)
  (Real.sqrt (center M 2 - (K4 M - v^2) / (2*v) - v), Real.sqrt v)

lemma getParams_eq (μ σ a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    getParams (raw μ σ a b) = (a,b) := by
  obtain ⟨h2,h4,h6⟩ := centeredParams μ σ a b
  unfold getParams
  dsimp only
  rw [h2,h4,h6, invB_eq σ b hb]
  have h : a^2 + σ^2 + b^2 - (b^4 + 2*σ^2*b^2 - (b^2)^2)/(2*b^2) - b^2 = a^2 := by
    field_simp [hb.ne']
    ring
  rw [h, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le]

lemma measurableParams : Measurable getParams := by
  have hc (k : ℕ) := (continuousCenter k).measurable
  have h4 : Measurable K4 := by unfold K4; fun_prop
  have h6 : Measurable K6 := by unfold K6; fun_prop
  have hArc : Measurable Real.arcsin := Real.continuous_arcsin.measurable
  have hv : Measurable (fun M => invB (K4 M) (K6 M)) := by unfold invB; fun_prop
  unfold getParams
  dsimp only
  fun_prop

lemma continuousAtParams (μ σ a b : ℝ) (hb : 0 < b) : ContinuousAt getParams (raw μ σ a b) := by
  let M := raw μ σ a b
  obtain ⟨_,h4,h6⟩ := centeredParams μ σ a b
  have hc (k : ℕ) : ContinuousAt (fun N => center N k) M := (continuousCenter k).continuousAt
  have hK4 : ContinuousAt K4 M := by unfold K4; fun_prop
  have hK6 : ContinuousAt K6 M := by unfold K6; fun_prop
  have hpos : 0 < K4 M := by change 0 < K4 (raw μ σ a b); rw [h4]; positivity
  have hr : Real.sqrt (K4 M) ^ 3 ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.mpr hpos).ne'
  have hval : invB (K4 M) (K6 M) = b^2 := by dsimp [M]; rw [h4,h6,invB_eq σ b hb]
  have hv : ContinuousAt (fun N => invB (K4 N) (K6 N)) M := by
    unfold invB
    fun_prop (disch := assumption)
  have hv0 : 2 * invB (K4 M) (K6 M) ≠ 0 := by rw [hval]; positivity
  change ContinuousAt getParams M
  unfold getParams
  dsimp only
  fun_prop (disch := assumption)

lemma estimators : ∃ estimate : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ,
      (∀ n : ℕ, Measurable (estimate n)) ∧
      ∀ (μ σ a b : ℝ), 0 < a → 0 < b →
        ∀ P : Measure (ℕ → ℝ), IsProbabilityMeasure P →
          iIndepFun (fun (i : ℕ) (xs : ℕ → ℝ) => xs i) P →
          (∀ i : ℕ, Measure.map (fun xs : ℕ → ℝ => xs i) P = marginalLaw μ σ a b) →
          ∀ᵐ xs ∂P, Tendsto (fun n : ℕ => estimate n (fun i : Fin n => xs (i : ℕ))) atTop (𝓝 (a,b)) := by
  refine ⟨fun n xs => getParams (emp n xs), ?_, ?_⟩
  · intro n
    apply measurableParams.comp
    apply measurable_pi_lambda
    intro k
    unfold emp
    exact (Finset.measurable_fun_sum _ (fun i _ => by fun_prop)).div_const _
  · intro μ σ a b ha hb P hP hI hD
    have h := consistentEmpirical _ (fun k => (moments μ σ a b k).1) P hI hD
    filter_upwards [h] with xs hxs
    have hconv : Tendsto (fun n : ℕ => emp n (fun i => xs i)) atTop (𝓝 (raw μ σ a b)) := by
      apply tendsto_pi_nhds.mpr
      intro k
      have hk := (moments μ σ a b k).2
      change (∫ x, x^k ∂marginalLaw μ σ a b) = _ at hk
      rw [← hk]
      exact hxs k
    rw [← getParams_eq μ σ a b ha hb]
    exact (continuousAtParams μ σ a b hb).tendsto.comp hconv

end OMA.RandomNormal

theorem OMA.solution : type_of% @OMA.S_mo_184818.main := by
  refine ⟨?_, OMA.RandomNormal.estimators⟩
  intro μ σ a b ha hb
  dsimp only
  refine ⟨OMA.RandomNormal.density μ σ a b ha hb, ?_, OMA.RandomNormal.moments μ σ a b⟩
  rw [OMA.RandomNormal.signedLaw, ← OMA.RandomNormal.convMap _ _ (fun p => p.1 * p.2) (by fun_prop),
    OMA.RandomNormal.convInner σ b hb]
