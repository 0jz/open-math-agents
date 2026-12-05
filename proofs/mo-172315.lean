import OMAStatements.S_mo_172315

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace OMA.S_mo_172315

noncomputable def V (n : ℕ) : NNReal := Real.toNNReal (Real.rpow ((n : ℝ) + 1) (-(4 : ℝ)))
noncomputable def g (n : ℕ) : Measure ℝ := gaussianReal 0 (V n)
instance (n : ℕ) : IsProbabilityMeasure (g n) := by unfold g; infer_instance
lemma law_eq : coordinateLaw 4 = Measure.infinitePi g := rfl
instance : IsProbabilityMeasure (coordinateLaw 4) := by rw [law_eq]; infer_instance

lemma Vval (n : ℕ) : (V n : ℝ) = ((n : ℝ) + 1) ^ (-(4 : ℝ)) :=
  Real.coe_toNNReal _ (Real.rpow_nonneg (by positivity) _)
lemma Vpos (n : ℕ) : 0 < (V n : ℝ) := by rw [Vval]; exact Real.rpow_pos_of_pos (by positivity) _
lemma Vne (n : ℕ) : V n ≠ 0 := by
  intro h
  simpa [h] using Vpos n

abbrev C (a : ℝ) : Set ℝ := Icc (-a) a

lemma sq_bound {x a : ℝ} (hx : x ∈ C a) : x^2 ≤ a^2 := by
  rcases hx with ⟨h₁,h₂⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ a + x by linarith)]

noncomputable def peak (v : NNReal) : ℝ := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
lemma peak_nn (v : NNReal) : 0 ≤ peak v := by unfold peak; positivity

lemma gaussian_upper (v : NNReal) (hv : v ≠ 0) (s : Set ℝ) :
    gaussianReal 0 v s ≤ ENNReal.ofReal (peak v) * volume s := by
  rw [gaussianReal_apply _ hv, ← Measure.restrict_apply_univ, ← lintegral_const]
  apply lintegral_mono
  intro x
  apply ENNReal.ofReal_le_ofReal
  have hx : Real.exp (-(x^2) / (2 * (v : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity))
  simpa [gaussianPDFReal, peak, one_div] using mul_le_of_le_one_right (peak_nn v) hx

lemma gaussian_lower (v : NNReal) (hv : v ≠ 0) {s : Set ℝ} (hs : MeasurableSet s)
    (d : ℝ) (hd : ∀ x ∈ s, d ≤ Real.exp (-(x^2) / (2 * (v : ℝ)))) :
    ENNReal.ofReal (peak v * d) * volume s ≤ gaussianReal 0 v s := by
  rw [gaussianReal_apply _ hv, ← Measure.restrict_apply_univ, ← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  apply ENNReal.ofReal_le_ofReal
  simpa [gaussianPDFReal, peak, one_div] using mul_le_mul_of_nonneg_left (hd x hx) (peak_nn v)

lemma small_density {x k : ℝ} {v : NNReal} (hv : 0 < (v : ℝ))
    (hx : x^2 ≤ k^2) (hk : k^2 ≤ (v : ℝ) / 50) :
    (99 : ℝ) / 100 ≤ Real.exp (-(x^2) / (2 * (v : ℝ))) := by
  apply le_trans _ (Real.add_one_le_exp _)
  have hh : -(1:ℝ)/100 ≤ -(x^2) / (2 * (v : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith
  linarith

lemma g_pos (n : ℕ) (a : ℝ) (ha : 0 < a) : 0 < g n (C a) := by
  let e := Real.exp (-(a^2) / (2 * (V n : ℝ)))
  have hp : 0 < peak (V n) := by
    unfold peak
    have := Vpos n
    positivity
  refine (show 0 < ENNReal.ofReal (peak (V n) * e) * volume (C a) by
    rw [Real.volume_Icc]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (mul_pos hp (Real.exp_pos _))).ne'
      (ENNReal.ofReal_pos.2 (by linarith)).ne').trans_le ?_
  apply gaussian_lower _ (Vne n) measurableSet_Icc
  intro x hx
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg (sq_bound hx)) (by positivity)

lemma g_tail (n : ℕ) {a : ℝ} (ha : 0 < a) : g n (C a)ᶜ ≤ ENNReal.ofReal ((V n : ℝ) / a^2) := by
  have hme : Measurable (fun x : ℝ => ENNReal.ofReal (x^2)) := by fun_prop
  have hsub : (C a)ᶜ ⊆ {x : ℝ | ENNReal.ofReal (a^2) ≤ ENNReal.ofReal (x^2)} := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have h' : ¬ (-a ≤ x ∧ x ≤ a) := hx
    push Not at h'
    by_cases h : -a ≤ x
    · have := h' h
      nlinarith
    · have : x < -a := lt_of_not_ge h
      nlinarith
  have hint : Integrable (fun x : ℝ => x ^ 2) (g n) := (memLp_id_gaussianReal 2).integrable_sq
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := V n)
  rw [variance_eq_integral (show Measurable (fun x : ℝ => x) from measurable_id).aemeasurable,
    integral_id_gaussianReal] at hv
  simp only [sub_zero] at hv
  have hval : (∫⁻ x : ℝ, ENNReal.ofReal (x^2) ∂g n) = ENNReal.ofReal (V n : ℝ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg x)]
    exact congrArg ENNReal.ofReal hv
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hme.aemeasurable (by positivity) (by simp)).trans ?_)
  rw [hval, ENNReal.ofReal_div_of_pos (by positivity : 0 < a^2)]

lemma tprod_split (f : ℕ → ℝ≥0∞) (hf : ∀ n, f n ≤ 1) (N : ℕ) :
    (∏ n ∈ Finset.range N, f n) * (∏' n : ℕ, f (n+N)) = ∏' n, f n := by
  have hf' := (ENNReal.multipliable_of_le_one hf).tendsto_prod_tprod_nat
  have hs : Tendsto (fun n : ℕ => N+n) atTop atTop := by
    refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b, fun n hn => ?_⟩
    omega
  have htail := (ENNReal.multipliable_of_le_one (fun n => hf (n+N))).tendsto_prod_tprod_nat
  have ht : (∏ n ∈ Finset.range N, f n) ≠ ⊤ := ENNReal.prod_ne_top (fun n _ => ((hf n).trans_lt ENNReal.one_lt_top).ne)
  have hh := ENNReal.Tendsto.const_mul htail (a := ∏ n ∈ Finset.range N, f n) (Or.inr ht)
  refine tendsto_nhds_unique hh ?_
  have hfun : (fun m : ℕ => ∏ i ∈ Finset.range (N+m), f i) =
      fun m : ℕ => (∏ i ∈ Finset.range N, f i) * ∏ i ∈ Finset.range m, f (i+N) := by
    funext m
    rw [Finset.prod_range_add]
    simp only [Nat.add_comm N]
  rw [← hfun]
  exact hf'.comp hs

lemma tprod_compare (f b : ℕ → ℝ≥0∞) (hf : ∀ n, f n ≤ 1) (hb : ∀ n, b n ≤ 1)
    (q : ℝ≥0∞) (N : ℕ) (h₁ : ∀ n < N, f n ≤ q*b n) (h₂ : ∀ n ≥ N, f n = b n) :
    ∏' n, f n ≤ q^N * ∏' n, b n := by
  rw [← tprod_split f hf N, ← tprod_split b hb N, ← mul_assoc]
  have hh : (fun n => f (n+N)) = fun n => b (n+N) := funext fun n => h₂ _ (by omega)
  rw [hh]
  apply mul_le_mul_left
  calc
    _ ≤ ∏ n ∈ Finset.range N, (q*b n) := Finset.prod_le_prod' (fun n hn => h₁ n (Finset.mem_range.1 hn))
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

set_option maxHeartbeats 1600000 in
lemma rect_positive (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hs : Summable (fun n => (V n : ℝ) / (a n)^2)) :
    0 < coordinateLaw 4 (univ.pi (fun n => C (a n))) := by
  let d (i : ℕ) := (V i : ℝ) / (a i)^2
  let f (i : ℕ) := g i (C (a i))
  have lim := tendsto_sum_nat_add d
  obtain ⟨N,hN⟩ := (lim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists
  let ν := Measure.infinitePi (fun i : ℕ => g (i+N))
  let B := univ.pi (fun i : ℕ => C (a (i+N)))
  have hBc : Bᶜ = ⋃ i : ℕ, (fun x : ℕ → ℝ => x i) ⁻¹' (C (a (i+N)))ᶜ := by
    ext x
    simp only [B, mem_compl_iff, mem_univ_pi, mem_iUnion, mem_preimage, not_forall]
  have hbad : ν Bᶜ < 1 := by
    rw [hBc]
    refine (measure_iUnion_le _).trans_lt ?_
    have ht : ∀ i : ℕ, ν ((fun x : ℕ → ℝ => x i) ⁻¹' (C (a (i+N)))ᶜ) ≤ ENNReal.ofReal (d (i+N)) := by
      intro i
      have hsm : MeasurableSet ((C (a (i+N)))ᶜ) := measurableSet_Icc.compl
      exact ((measurePreserving_eval_infinitePi (fun i : ℕ => g (i+N)) i).measure_preimage hsm.nullMeasurableSet).le.trans (g_tail _ (ha _))
    exact (ENNReal.tsum_le_tsum ht).trans_lt (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ((summable_nat_add_iff N).2 hs)]
      simpa using (ENNReal.ofReal_lt_ofReal_iff (show (0:ℝ) < 1 by norm_num)).2 hN)
  have hB : MeasurableSet B := MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Icc)
  have hgood : 0 < ν B := by
    have hh := measure_compl (μ := ν) hB.compl (measure_lt_top ν _).ne
    rw [compl_compl, measure_univ] at hh
    rw [hh]
    exact tsub_pos_of_lt hbad
  have htail : 0 < ∏' n : ℕ, f (n+N) := by
    change 0 < (Measure.infinitePi (fun i : ℕ => g (i+N))) (univ.pi fun i => C (a (i+N))) at hgood
    rwa [Measure.infinitePi_pi_univ _ (fun _ => measurableSet_Icc)] at hgood
  rw [law_eq, Measure.infinitePi_pi_univ _ (fun _ => measurableSet_Icc), ← tprod_split f (fun _ => prob_le_one) N]
  exact ENNReal.mul_pos (Finset.prod_ne_zero_iff.2 (fun i _ => (g_pos i _ (ha i)).ne')) htail.ne'

set_option maxHeartbeats 1600000 in
lemma ball_positive {k : ℝ} (hk : 0 < k) : 0 < coordinateLaw 4 (openBallEvent k) := by
  let b (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(2 : ℝ))
  have hb : Summable b := by
    simpa only [b, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) 1).2 (Real.summable_nat_rpow.2 (by norm_num))
  have hb₀ (n : ℕ) : 0 ≤ b n := Real.rpow_nonneg (by positivity) _
  let T := ∑' n, b n
  have hT : 0 ≤ T := tsum_nonneg hb₀
  let d := k / (T+1)
  have hd : 0 < d := div_pos hk (by positivity)
  let a (n : ℕ) : ℝ := d / ((n:ℝ)+1)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have hb' (n : ℕ) : b n = (((n:ℝ)+1)^2)⁻¹ := by
    change ((n:ℝ)+1) ^ (-(2:ℝ)) = _
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  have h₁ (n : ℕ) : (a n)^2 = d^2 * b n := by
    rw [hb']
    change (d / ((n:ℝ)+1))^2 = _
    rw [div_pow, div_eq_mul_inv]
  have h₂ (n : ℕ) : (V n : ℝ) / (a n)^2 = (d^2)⁻¹ * b n := by
    rw [Vval, h₁, hb', Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hh : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hd.ne']
  have hsa : Summable (fun n => (a n)^2) := by simpa only [h₁] using hb.mul_left (d^2)
  have hsmall : (∑' n, (a n)^2) < k^2 := by
    simp only [h₁, tsum_mul_left]
    change d^2 * T < k^2
    dsimp [d]
    rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (sq_pos_of_pos hk) (show 0 < (T+1)^2 - T by nlinarith [sq_nonneg T])]
  refine (rect_positive a ha (by simpa only [h₂] using hb.mul_left ((d^2)⁻¹))).trans_le (measure_mono ?_)
  intro x hx
  have hle (n : ℕ) : (x n)^2 ≤ (a n)^2 := sq_bound (hx n (mem_univ n))
  have hsx := hsa.of_nonneg_of_le (fun n => sq_nonneg (x n)) hle
  exact ⟨hsx, (hsx.tsum_le_tsum hle hsa).trans_lt hsmall⟩

noncomputable def pairLaw (n : ℕ) : Measure (Fin 2 → ℝ) := Measure.infinitePi (fun i : Fin 2 => g (2*n+i.val))
instance (n : ℕ) : IsProbabilityMeasure (pairLaw n) := by unfold pairLaw; infer_instance

def pairIndex : ℕ × Fin 2 ≃ ℕ where
  toFun p := 2*p.1+p.2.val
  invFun n := (n / 2, ⟨n % 2, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by
    rcases p with ⟨n,i⟩
    apply Prod.ext
    · change (2*n+i.val)/2 = n
      have := i.isLt
      omega
    · apply Fin.ext
      change (2*n+i.val)%2 = i.val
      have := i.isLt
      omega
  right_inv n := by change 2*(n/2)+n%2 = n; omega

def block (x : ℕ → ℝ) (n : ℕ) (i : Fin 2) := x (2*n+i.val)
lemma block_meas : Measurable block :=
  measurable_pi_lambda _ (fun _ => measurable_pi_lambda _ (fun _ => measurable_pi_apply _))

set_option maxHeartbeats 3000000 in
lemma block_map : Measure.map block (coordinateLaw 4) = Measure.infinitePi pairLaw := by
  rw [law_eq]
  have h := Measure.infinitePi_map_piCongrLeft (fun p : ℕ × Fin 2 => g (pairIndex p)) pairIndex.symm
  have h' : (fun i => g (pairIndex (pairIndex.symm i))) = g := by simp
  rw [h'] at h
  have he : block = MeasurableEquiv.curry ℕ (Fin 2) ℝ ∘ MeasurableEquiv.piCongrLeft (fun _ : ℕ × Fin 2 => ℝ) pairIndex.symm := by
    funext x n i
    rw [Function.comp_apply, MeasurableEquiv.curry_apply]
    have hh := MeasurableEquiv.piCongrLeft_apply_apply pairIndex.symm (β := fun _ => ℝ) x (pairIndex (n,i))
    change x (pairIndex (n,i)) = _
    simpa only [Equiv.symm_apply_apply] using hh.symm
  rw [he, ← Measure.map_map (MeasurableEquiv.curry ℕ (Fin 2) ℝ).measurable
    (MeasurableEquiv.piCongrLeft (fun _ : ℕ × Fin 2 => ℝ) pairIndex.symm).measurable, h]
  unfold pairLaw
  rw [Measure.infinitePi_map_curry (fun (n : ℕ) (i : Fin 2) => g (pairIndex (n,i)))]
  rfl

lemma block_apply (A : ℕ → Set (Fin 2 → ℝ)) (hA : ∀ n, MeasurableSet (A n)) :
    coordinateLaw 4 (block ⁻¹' univ.pi A) = ∏' n, pairLaw n (A n) := by
  rw [← Measure.map_apply block_meas (MeasurableSet.pi countable_univ (fun i _ => hA i)), block_map,
    Measure.infinitePi_pi_univ _ hA]

def energy (x : ℕ → ℝ) (n : ℕ) : ℝ := (block x n 0)^2 + (block x n 1)^2

set_option maxHeartbeats 1600000 in
lemma block_tsum (x : ℕ → ℝ) (hx : Summable (fun i => (x i)^2)) :
    Summable (energy x) ∧ (∑' n, energy x n) = ∑' i, (x i)^2 := by
  have h₀ : Summable (fun n : ℕ => (x (2*n))^2) := hx.comp_injective (by intro a b h; change 2*a = 2*b at h; omega)
  have h₁ : Summable (fun n : ℕ => (x (2*n+1))^2) := hx.comp_injective (by intro a b h; change 2*a+1 = 2*b+1 at h; omega)
  change Summable (fun n : ℕ => (x (2*n))^2 + (x (2*n+1))^2) ∧ _
  refine ⟨h₀.add h₁, ?_⟩
  change (∑' n : ℕ, ((x (2*n))^2 + (x (2*n+1))^2)) = _
  exact (h₀.tsum_add h₁).trans (tsum_even_add_odd (f := fun i => (x i)^2) h₀ h₁)

lemma block_summable (x : ℕ → ℝ) (hx : Summable (energy x)) : Summable (fun i => (x i)^2) := by
  have he : ∀ n, energy x n = (x (2*n))^2 + (x (2*n+1))^2 := by intros; rfl
  exact Summable.even_add_odd (f := fun i => (x i)^2)
    (hx.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by rw [he]; linarith [sq_nonneg (x (2*n+1))]))
    (hx.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by rw [he]; linarith [sq_nonneg (x (2*n))]))

def box (s t : Set ℝ) : Set (Fin 2 → ℝ) := (fun x => (x 0, x 1)) ⁻¹' (s ×ˢ t)

lemma box_m (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) : MeasurableSet (box s t) :=
  (hs.prod ht).preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))

lemma pair_box (n : ℕ) (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    pairLaw n (box s t) = g (2*n) s * g (2*n+1) t := by
  let A : Fin 2 → Set ℝ := fun i => if i = 0 then s else t
  have hA : ∀ i, MeasurableSet (A i) := by intro i; fin_cases i <;> simpa [A]
  have he : box s t = univ.pi A := by
    ext x
    simp only [box, mem_preimage, mem_prod, mem_univ_pi, Fin.forall_fin_two]
    simp [A]
  rw [he, pairLaw, Measure.infinitePi_eq_pi, Measure.pi_pi, Fin.prod_univ_two]
  simp [A]

lemma rect_block (r : ℕ → ℝ) : univ.pi (fun n => C (r n)) =
    block ⁻¹' univ.pi (fun n => box (C (r (2*n))) (C (r (2*n+1)))) := by
  ext x
  simp only [mem_univ_pi, mem_preimage]
  constructor
  · intro h n
    exact ⟨h (2*n), h (2*n+1)⟩
  · intro h i
    have hi : i = 2*(i/2) + i%2 := by omega
    have hh : i%2 = 0 ∨ i%2 = 1 := by omega
    rcases h (i/2) with ⟨h₀,h₁⟩
    change x (2*(i/2)) ∈ C (r (2*(i/2))) at h₀
    change x (2*(i/2)+1) ∈ C (r (2*(i/2)+1)) at h₁
    rcases hh with hh | hh <;> rw [hh] at hi
    · simpa only [Nat.add_zero] using hi ▸ h₀
    · exact hi ▸ h₁

-- Enlarge each two-coordinate section in area while reducing its maximal energy.
def expanded (R : ℝ) : Set (Fin 2 → ℝ) :=
  box (C (7*R/10)) (C (7*R/10)) ∪ box (Ioc (7*R/10) (17*R/20)) (C (R/2))

lemma expanded_m (R : ℝ) : MeasurableSet (expanded R) :=
  (box_m _ _ measurableSet_Icc measurableSet_Icc).union (box_m _ _ measurableSet_Ioc measurableSet_Icc)

lemma expanded_sq {R : ℝ} (hR : 0 ≤ R) {x : Fin 2 → ℝ} (hx : x ∈ expanded R) :
    (x 0)^2 + (x 1)^2 ≤ (99:ℝ)/100 * R^2 := by
  rcases hx with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · nlinarith [sq_bound h₀, sq_bound h₁, sq_nonneg R]
  · have hx₀ : x 0 ∈ C (17*R/20) := ⟨by linarith [h₀.1], h₀.2⟩
    nlinarith [sq_bound hx₀, sq_bound h₁, sq_nonneg R]

lemma ofReal_mul_four (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ENNReal.ofReal a * ENNReal.ofReal b * (ENNReal.ofReal c * ENNReal.ofReal d) =
      ENNReal.ofReal (a*b*(c*d)) := by
  rw [ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hc]

set_option maxHeartbeats 1600000 in
lemma expanded_measure (n : ℕ) {a b R k : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hR : 0 ≤ R) (hR2 : R^2 = a^2+b^2) (hk : R^2 ≤ k^2)
    (hv₀ : k^2 ≤ (V (2*n) : ℝ)/50) (hv₁ : k^2 ≤ (V (2*n+1) : ℝ)/50) :
    pairLaw n (box (C a) (C b)) ≤ ENNReal.ofReal (99/100) * pairLaw n (expanded R) := by
  have hl (j : ℕ) (hv : k^2 ≤ (V j : ℝ)/50) {s : Set ℝ} (hs : MeasurableSet s)
      (hss : ∀ x ∈ s, x^2 ≤ R^2) :
      ENNReal.ofReal (peak (V j) * (99/100)) * volume s ≤ g j s :=
    gaussian_lower _ (Vne j) hs _ (fun x hx => small_density (Vpos j) ((hss x hx).trans hk) hv)
  have hc (x : ℝ) (hx : x ∈ C (7*R/10)) : x^2 ≤ R^2 := by
    nlinarith [sq_bound hx, sq_nonneg R]
  have hd (x : ℝ) (hx : x ∈ Ioc (7*R/10) (17*R/20)) : x^2 ≤ R^2 := by
    have h : x ∈ C (17*R/20) := ⟨by linarith [hx.1], hx.2⟩
    nlinarith [sq_bound h, sq_nonneg R]
  have he (x : ℝ) (hx : x ∈ C (R/2)) : x^2 ≤ R^2 := by
    nlinarith [sq_bound hx, sq_nonneg R]
  have hdis : Disjoint (box (C (7*R/10)) (C (7*R/10)))
      (box (Ioc (7*R/10) (17*R/20)) (C (R/2))) := by
    exact Set.disjoint_left.2 (fun x hx hy => (not_lt_of_ge hx.1.2) hy.1.1)
  rw [expanded, measure_union hdis (box_m _ _ measurableSet_Ioc measurableSet_Icc),
    pair_box _ _ _ measurableSet_Icc measurableSet_Icc,
    pair_box _ _ _ measurableSet_Ioc measurableSet_Icc,
    pair_box _ _ _ measurableSet_Icc measurableSet_Icc]
  refine (mul_le_mul' (gaussian_upper _ (Vne (2*n)) _) (gaussian_upper _ (Vne (2*n+1)) _)).trans ?_
  refine le_trans ?_ (mul_le_mul_right (add_le_add
    (mul_le_mul' (hl _ hv₀ measurableSet_Icc hc) (hl _ hv₁ measurableSet_Icc hc))
    (mul_le_mul' (hl _ hv₀ measurableSet_Ioc hd) (hl _ hv₁ measurableSet_Icc he))) _)
  let p := peak (V (2*n))
  let q := peak (V (2*n+1))
  have hp : 0 ≤ p := peak_nn _
  have hq : 0 ≤ q := peak_nn _
  have hab : (a+a) * (b+b) ≤ 2*R^2 := by nlinarith [sq_nonneg (a-b)]
  have hstrip : 0 ≤ 17*R/20 - 7*R/10 := by linarith
  simp only [Real.volume_Icc, Real.volume_Ioc, sub_neg_eq_add]
  change ENNReal.ofReal p * ENNReal.ofReal (a+a) * (ENNReal.ofReal q * ENNReal.ofReal (b+b)) ≤ _
  rw [ofReal_mul_four _ _ _ _ hp (by positivity) hq]
  rw [ofReal_mul_four _ _ _ _ (mul_nonneg hp (by norm_num)) (by positivity) (mul_nonneg hq (by norm_num)),
    ofReal_mul_four _ _ _ _ (mul_nonneg hp (by norm_num)) hstrip (mul_nonneg hq (by norm_num))]
  rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg hp (by norm_num)) hstrip) (by positivity)),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 99/100)]
  apply ENNReal.ofReal_le_ofReal
  calc
    p * (a+a) * (q * (b+b)) = (p*q)*((a+a)*(b+b)) := by ring
    _ ≤ (p*q)*(2*R^2) := mul_le_mul_of_nonneg_left hab (mul_nonneg hp hq)
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg R)]

lemma zero_rect (r : ℕ → ℝ) (h : r 0 = 0) : coordinateLaw 4 (univ.pi (fun n => C (r n))) = 0 := by
  rw [law_eq]
  refine le_antisymm ((measure_mono (show univ.pi (fun n => C (r n)) ⊆
    (fun x : ℕ → ℝ => x 0) ⁻¹' C 0 from fun x hx => h ▸ hx 0 (mem_univ 0))).trans ?_) zero_le
  have hm : MeasurableSet (C 0) := measurableSet_Icc
  rw [(measurePreserving_eval_infinitePi g 0).measure_preimage hm.nullMeasurableSet]
  simpa [g] using gaussian_upper _ (Vne 0) (C 0)

set_option maxHeartbeats 3000000 in
lemma ratio_bound (N : ℕ) (hN : 0 < N) (k : ℝ)
    (hv : ∀ i < 2*N, k^2 ≤ (V i : ℝ)/50) :
    rectangleSup 4 k ≤ ENNReal.ofReal (99/100)^N * coordinateLaw 4 (openBallEvent k) := by
  apply iSup_le
  rintro ⟨r,hr,hs,hk⟩
  change coordinateLaw 4 (univ.pi (fun n => C (r n))) ≤ _
  by_cases hzero : r 0 = 0
  · rw [zero_rect _ hzero]; exact zero_le
  let R (n : ℕ) := Real.sqrt (energy r n)
  have h₀ (n : ℕ) : 0 ≤ energy r n := by unfold energy; positivity
  have hR (n : ℕ) : (R n)^2 = energy r n := Real.sq_sqrt (h₀ n)
  have hst := block_tsum r hs
  let A (n : ℕ) := box (C (r (2*n))) (C (r (2*n+1)))
  let B (n : ℕ) := if n < N then expanded (R n) else A n
  have ha (n : ℕ) : MeasurableSet (A n) := box_m _ _ measurableSet_Icc measurableSet_Icc
  have hb (n : ℕ) : MeasurableSet (B n) := by
    unfold B
    split_ifs
    · exact expanded_m _
    · exact ha n
  have hsub : (block ⁻¹' univ.pi B) ⊆ openBallEvent k := by
    intro x hx
    have hle (n : ℕ) : energy x n ≤ energy r n := by
      have hmem := hx n (mem_univ n)
      by_cases hn : n < N
      · have h := expanded_sq (Real.sqrt_nonneg _) (by simpa only [B, if_pos hn] using hmem)
        change energy x n ≤ _ at h
        rw [hR n] at h
        exact h.trans (by linarith [h₀ n])
      · have h : block x n ∈ A n := by simpa only [B, if_neg hn] using hmem
        exact add_le_add (sq_bound h.1) (sq_bound h.2)
    have hstrict : energy x 0 < energy r 0 := by
      have hmem := hx 0 (mem_univ 0)
      have h := expanded_sq (Real.sqrt_nonneg _) (by simpa only [B, if_pos hN] using hmem)
      change energy x 0 ≤ _ at h
      rw [hR 0] at h
      have hpos : 0 < energy r 0 := by
        change 0 < (r 0)^2 + (r 1)^2
        exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (lt_of_le_of_ne (hr 0) (Ne.symm hzero))) (sq_nonneg _)
      exact h.trans_lt (by linarith)
    have hxS := hst.1.of_nonneg_of_le (fun n => show 0 ≤ energy x n from add_nonneg (sq_nonneg _) (sq_nonneg _)) hle
    have hxS' := block_summable x hxS
    refine ⟨hxS', ?_⟩
    rw [← (block_tsum x hxS').2]
    exact (Summable.tsum_lt_tsum hle hstrict hxS hst.1).trans_le (hst.2.trans_le hk)
  have hball := measure_mono (μ := coordinateLaw 4) hsub
  rw [block_apply _ hb] at hball
  rw [rect_block, block_apply _ ha]
  refine (tprod_compare (fun n => pairLaw n (A n)) (fun n => pairLaw n (B n))
    (fun _ => prob_le_one) (fun _ => prob_le_one) _ N ?_ ?_).trans (mul_le_mul_right hball _)
  · intro n hn
    have hk' : (R n)^2 ≤ k^2 := by
      rw [hR]
      exact (hst.1.le_tsum n (fun i _ => h₀ i)).trans (hst.2.trans_le hk)
    simpa only [A, B, if_pos hn] using expanded_measure n (hr (2*n)) (hr (2*n+1))
      (Real.sqrt_nonneg (energy r n)) (hR n) hk' (hv _ (by omega)) (hv _ (by omega))
  · intro n hn
    simp only [B, if_neg (not_lt.mpr hn)]

end OMA.S_mo_172315

open OMA.S_mo_172315

set_option maxHeartbeats 1600000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172315.main) := by
  intro h
  obtain ⟨c,hc,h⟩ := h 4 (by norm_num)
  have hlim : Tendsto (fun N : ℕ => ((99:ℝ)/100)^N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N,hNc⟩ := (eventually_atTop.1 (hlim.eventually (gt_mem_nhds hc)))
  let M := N+1
  have hM : 0 < M := Nat.succ_pos _
  let k := Real.sqrt ((V (2*M) : ℝ)/50)
  have hp : 0 < (V (2*M) : ℝ)/50 := div_pos (Vpos _) (by norm_num)
  have hk : 0 < k := Real.sqrt_pos.2 hp
  have hv (i : ℕ) (hi : i < 2*M) : k^2 ≤ (V i : ℝ)/50 := by
    change (Real.sqrt ((V (2*M):ℝ)/50))^2 ≤ _
    rw [Real.sq_sqrt hp.le]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [Vval, Vval]
    have hcast : (i:ℝ) ≤ ((2*M : ℕ) : ℝ) := by exact_mod_cast hi.le
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add hcast le_rfl) (by norm_num)
  have hh := (h k hk).trans (ratio_bound M hM k hv)
  have ht : ENNReal.ofReal (99/100)^M < ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 99/100)]
    exact (ENNReal.ofReal_lt_ofReal_iff hc).2 (hNc M (Nat.le_succ N))
  have hlt := (ENNReal.mul_lt_mul_iff_left (ball_positive hk).ne' (measure_lt_top _ _).ne).2 ht
  exact (not_lt_of_ge hh) hlt
