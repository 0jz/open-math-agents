import OMAStatements.S_mo_145742

open MeasureTheory Set Filter OMA.S_mo_145742
open scoped ENNReal Topology

namespace OMA.Concentration

abbrev TP := ℝ × Phase

def J : Set ℝ := Ioc 0 1

def S (r : ℝ) : Set Phase := Ioc 0 (r ^ 2) ×ˢ (J ×ˢ (J ×ˢ univ))

def B (r : ℝ) : Set TP := univ ×ˢ S r

lemma Sm (r : ℝ) : MeasurableSet (S r) :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod (measurableSet_Ioc.prod MeasurableSet.univ))

lemma Bm (r : ℝ) : MeasurableSet (B r) := MeasurableSet.univ.prod (Sm r)

lemma phase_vol (ν : Measure Velocity) [IsFiniteMeasure ν] (r : ℝ) :
    phaseMeasure ν (S r) = ENNReal.ofReal (r ^ 2) * ν univ := by
  simp [phaseMeasure, S, J, Measure.prod_prod, Real.volume_Ioc]

lemma box_vol (ν : Measure Velocity) [IsFiniteMeasure ν] (r : ℝ) (hr : r ≤ 1) (hp : 0 ≤ r) :
    boxMeasure ν (B r) = ENNReal.ofReal (r ^ 2) * ν univ := by
  have h : Ioc (0 : ℝ) (r ^ 2) ∩ Ioc 0 1 = Ioc 0 (r ^ 2) :=
    inter_eq_left.mpr (Ioc_subset_Ioc_right (by nlinarith))
  norm_num [boxMeasure, B, S, Measure.prod_prod, Measure.restrict_apply,
    measurableSet_Ioc, h, J, Real.volume_Ioc]

noncomputable def pulse (r : ℝ) : Phase → ℝ := (S r).indicator (fun _ => r⁻¹)

lemma pulse_local (r : ℝ) : LocallyIntegrable (pulse r) := by
  exact (locallyIntegrable_const _).indicator (Sm r)

variable (ν : Measure Velocity) [IsFiniteMeasure ν]

lemma pulse_lp (r : ℝ) : MemLp (pulse r) 2 (phaseMeasure ν) := by
  apply memLp_indicator_const 2 (Sm r)
  right
  rw [phase_vol]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

lemma energy (r : ℝ) (hr : 0 < r) :
    (∫ x, pulse r x ^ 2 ∂phaseMeasure ν) = ν.real univ := by
  have he : (fun x => pulse r x ^ 2) = (S r).indicator (fun _ => (r⁻¹)^2) := by
    funext x
    by_cases hx : x ∈ S r <;> simp [pulse, hx]
  rw [he, integral_indicator (Sm r), setIntegral_const, smul_eq_mul, measureReal_def,
    phase_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), inv_pow]
  rw [show r^2 * (ν univ).toReal * (r^2)⁻¹ = r^2 * (r^2)⁻¹ * (ν univ).toReal by ring,
    mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
  rfl

noncomputable def R (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
lemma Rpos (n : ℕ) : 0 < R n := by unfold R; positivity
lemma Rle (n : ℕ) : R n ≤ 1 := by
  unfold R
  apply div_le_one_of_le₀
  · linarith [Nat.cast_nonneg (α := ℝ) n]
  · positivity
lemma Ranti : Antitone R := by
  intro a b hab
  unfold R
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)

noncomputable def eps (n : ℕ) : ℝ := (1 + R n) / 2
lemma eps_lb (n : ℕ) : 1/2 ≤ eps n := by unfold eps; linarith [Rpos n]
lemma eps_mem (n : ℕ) : eps n ∈ Ioc (0 : ℝ) 1 := by
  constructor <;> unfold eps <;> linarith [Rpos n, Rle n]

noncomputable def rad (e : ℝ) : ℝ := if e ∈ Ioc (1/2 : ℝ) 1 then 2 * e - 1 else 1
lemma radpos (e : ℝ) : 0 < rad e := by
  unfold rad
  split
  · rename_i h
    linarith [h.1]
  · norm_num
lemma radle (e : ℝ) : rad e ≤ 1 := by
  unfold rad
  split
  · rename_i h
    linarith [h.2]
  · norm_num
lemma rad_eps (n : ℕ) : rad (eps n) = R n := by
  unfold rad
  rw [if_pos (show eps n ∈ Ioc (1/2 : ℝ) 1 from ⟨by unfold eps; linarith [Rpos n], (eps_mem n).2⟩)]
  unfold eps
  ring

lemma Bsub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : B a ⊆ B b := by
  intro p hp
  exact ⟨hp.1, Ioc_subset_Ioc_right (by nlinarith : a^2 ≤ b^2) hp.2.1, hp.2.2⟩

lemma Blim (p : TP) : ∀ᶠ n in atTop, p ∉ B (R n) := by
  by_cases hx : 0 < p.2.1
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / p.2.1)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hrn : R n < p.2.1 := by
      unfold R
      apply (div_lt_iff₀ (by positivity)).2
      have h := (div_lt_iff₀ hx).1 hN
      have h' : (N : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hh : R n ^ 2 ≤ R n := by nlinarith [Rpos n, Rle n]
    exact fun hp => (not_le_of_gt (hh.trans_lt hrn)) hp.2.1.2
  · exact Eventually.of_forall fun n hp => hx hp.2.1.1

noncomputable def weakInt (μ : Measure TP) (s : Set TP)
    (f : WeakSpace ℝ (Lp ℝ 1 μ)) : ℝ :=
  ∫ p in s, (weakToL1 f) p ∂μ

lemma weakInt_cont (μ : Measure TP) (s : Set TP) : Continuous (weakInt μ s) := by
  let L : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM.comp (LpToLpRestrictCLM TP ℝ ℝ μ 1 s)
  have h : Continuous (fun f : WeakSpace ℝ (Lp ℝ 1 μ) => L (weakToL1 f)) :=
    WeakBilin.eval_continuous _ L
  convert h using 1
  funext f
  change _ = L1.integralCLM (LpToLpRestrictCLM TP ℝ ℝ μ 1 s (weakToL1 f))
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact (integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ s _)).symm

lemma weakInt_lim (μ : Measure TP) (f : WeakSpace ℝ (Lp ℝ 1 μ)) :
    Tendsto (fun n => weakInt μ (B (R n)) f) atTop (𝓝 0) := by
  let F := weakToL1 f
  simp only [weakInt, ← integral_indicator (Bm _)]
  suffices H : Tendsto (fun n => ∫ p, (B (R n)).indicator (fun x => F x) p ∂μ) atTop
      (𝓝 (∫ _ : TP, (0 : ℝ) ∂μ)) by simpa only [integral_zero] using H
  refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖F p‖) ?_ ?_ (memLp_one_iff_integrable.mp (Lp.memLp F)).norm ?_
  · exact Eventually.of_forall fun n => (Lp.aestronglyMeasurable F).indicator (Bm _)
  · exact Eventually.of_forall fun n => Eventually.of_forall fun p => by
      by_cases hp : p ∈ B (R n) <;> simp [hp, F]
  · apply Eventually.of_forall
    intro p
    apply tendsto_const_nhds.congr'
    filter_upwards [Blim p] with n hpn
    simp [hpn]

lemma compact_contra (μ : Measure TP)
    (K : Set (WeakSpace ℝ (Lp ℝ 1 μ))) (hk : IsCompact K)
    (F : ℕ → WeakSpace ℝ (Lp ℝ 1 μ)) (hm : ∀ n, F n ∈ K)
    (c : ℝ) (hc : 0 < c) (h : ∀ n m : ℕ, n ≤ m → c ≤ weakInt μ (B (R n)) (F m)) : False := by
  classical
  let D := fun n => {f | c ≤ weakInt μ (B (R n)) f}
  have hd (n : ℕ) : IsClosed (D n) := isClosed_Ici.preimage (weakInt_cont μ _)
  obtain ⟨f, -, hf⟩ := hk.inter_iInter_nonempty D hd (fun u => by
    refine ⟨F (u.sup id), hm _, ?_⟩
    simp only [mem_iInter]
    intro i hi
    exact h i _ (Finset.le_sup (f := id) hi))
  have he : ∀ᶠ n in atTop, c ≤ weakInt μ (B (R n)) f := Eventually.of_forall fun n => mem_iInter.1 hf n
  exact (not_le_of_gt hc) (ge_of_tendsto (weakInt_lim μ f) he)

noncomputable def φ (e : ℝ) (_ : ℝ) : Phase → ℝ := pulse (rad e)

noncomputable def amp (e : ℝ) : ℝ := 2 * (rad e)⁻¹ + e * ((rad e)⁻¹)^2

lemma trans_eq (e : ℝ) : transformed φ e = (B (rad e)).indicator (fun _ => amp e) := by
  funext p
  have h : p ∈ B (rad e) ↔ p.2 ∈ S (rad e) := by simp [B]
  by_cases hp : p.2 ∈ S (rad e) <;> simp [transformed, φ, amp, pulse, hp, h]

lemma box_lp (e : ℝ) : MemLp (transformed φ e) 1 (boxMeasure ν) := by
  rw [trans_eq]
  apply memLp_indicator_const 1 (Bm _)
  right
  rw [box_vol ν _ (radle e) (radpos e).le]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

noncomputable def F (e : ℝ) : WeakSpace ℝ (Lp ℝ 1 (boxMeasure ν)) :=
  toWeakSpace ℝ _ ((box_lp ν e).toLp (transformed φ e))

lemma F_eq (e : ℝ) : (weakToL1 (F ν e) : TP → ℝ) =ᵐ[boxMeasure ν] transformed φ e := by
  unfold weakToL1 F
  rw [LinearEquiv.symm_apply_apply]
  exact (box_lp ν e).coeFn_toLp

lemma mass (n m : ℕ) (hnm : n ≤ m) :
    ν.real univ / 2 ≤ weakInt (boxMeasure ν) (B (R n)) (F ν (eps m)) := by
  unfold weakInt
  rw [integral_congr_ae (ae_restrict_of_ae (F_eq ν (eps m))), trans_eq, rad_eps,
    ← integral_indicator (Bm _)]
  have he : (B (R n)).indicator ((B (R m)).indicator (fun _ => amp (eps m))) =
      (B (R m)).indicator (fun _ => amp (eps m)) := by
    funext p
    by_cases hp : p ∈ B (R m)
    · have hn := Bsub (Rpos m).le (Ranti hnm) hp
      simp [hp, hn]
    · by_cases hn : p ∈ B (R n) <;> simp [hp, hn]
  rw [he, integral_indicator (Bm _), setIntegral_const, smul_eq_mul]
  simp only [measureReal_def, box_vol ν _ (Rle m) (Rpos m).le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  have ha : (1/2) * ((R m)⁻¹)^2 ≤ amp (eps m) := by
    unfold amp
    rw [rad_eps]
    nlinarith [inv_nonneg.mpr (Rpos m).le, mul_nonneg (sub_nonneg.mpr (eps_lb m)) (sq_nonneg (R m)⁻¹)]
  calc
    ν.real univ / 2 = ((R m)^2 * (ν univ).toReal) * (1/2 * ((R m)⁻¹)^2) := by
      rw [inv_pow, show (R m)^2 * (ν univ).toReal * (1/2 * ((R m)^2)⁻¹) =
        (ν univ).toReal / 2 * ((R m)^2 * ((R m)^2)⁻¹) by ring,
        mul_inv_cancel₀ (pow_ne_zero _ (Rpos m).ne'), mul_one, measureReal_def]
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)

end OMA.Concentration

open OMA.Concentration

theorem OMA.solution : type_of% @OMA.S_mo_145742.main := by
  intro ν hν hpos
  let _ : IsFiniteMeasure ν := hν
  have hc : 0 < ν.real univ := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  refine ⟨φ, ν.real univ + 1, by positivity, fun _ _ _ _ => rfl, ?_, ?_, F ν, fun e _ => F_eq ν e, ?_⟩
  · exact fun e _ _ => pulse_local (rad e)
  · intro e _ t _
    refine ⟨pulse_lp ν _, ?_⟩
    change (∫ x, pulse (rad e) x ^ 2 ∂phaseMeasure ν) < _
    rw [energy ν _ (radpos e)]
    linarith
  · intro hk
    exact compact_contra (boxMeasure ν) _ hk (fun n => F ν (eps n))
      (fun n => subset_closure ⟨eps n, eps_mem n, rfl⟩) (ν.real univ / 2) (by positivity) (mass ν)
