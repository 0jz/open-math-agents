import OMAStatements.S_mo_200488
import Mathlib

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_200488
open scoped ENNReal NNReal BigOperators Topology ProbabilityTheory

namespace OMA.Wiener

noncomputable instance : IsProbabilityMeasure gamma := by unfold gamma; infer_instance
lemma ev (i : ℕ) : MeasurePreserving (fun x : X => x i) gamma (gaussianReal 0 1) := by
  unfold gamma
  exact measurePreserving_eval_infinitePi _ _
lemma ev_indep : iIndepFun (fun (i : ℕ) (x : X) => x i) gamma :=
  iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
abbrev m (k : ℕ) : MeasurableSpace X := MeasurableSpace.comap (fun x : X => x k) inferInstance
lemma mle (k : ℕ) : m k ≤ (inferInstance : MeasurableSpace X) := (measurable_pi_apply k).comap_le

noncomputable def d (k : ℕ) : ℝ := 4 * Real.sqrt (k + 1)
lemma dpos (k : ℕ) : 0 < d k := by unfold d; positivity

def move (i : ℕ) (a : ℝ) (x : X) : X := fun k => x k + if k = i then a else 0
lemma move_meas (i : ℕ) (a : ℝ) : Measurable (move i a) :=
  measurable_pi_lambda _ fun _ => (measurable_pi_apply _).add_const _

lemma move_ac (i : ℕ) (a : ℝ) : gamma.map (move i a) ≪ gamma := by
  let r : X → ({k : ℕ // k ≠ i} → ℝ) := fun x k => x k
  have hr : Measurable r := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hI : IndepFun (fun x : X => x i) r gamma := by
    let S : Set ℕ := {i}
    have hd : Disjoint S Sᶜ := Set.disjoint_left.mpr fun _ hx hy => hy hx
    have hi := indep_iSup_of_disjoint mle (show iIndep m gamma from ev_indep) hd
    have h1 : m i ≤ ⨆ k ∈ S, m k := le_iSup_of_le i (le_iSup_of_le (by simp [S]) le_rfl)
    have h2 : MeasurableSpace.comap r inferInstance ≤ ⨆ k ∈ Sᶜ, m k := by
      rw [show r = (fun (x : X) (k : {j : ℕ // j ≠ i}) => x k) from rfl, MeasurableSpace.comap_process_pi]
      exact iSup_le fun k => le_iSup_of_le k.val (le_iSup_of_le k.property le_rfl)
    change Indep (m i) (MeasurableSpace.comap r inferInstance) gamma
    intro s t hs ht
    exact hi s t (h1 _ hs) (h2 _ ht)
  let F (b : ℝ) : X → ℝ × ({k : ℕ // k ≠ i} → ℝ) := fun x => (x i + b, r x)
  have hfm (b : ℝ) : Measurable (fun x : X => x i + b) := (ev i).measurable.add_const b
  have hm (b : ℝ) : Measurable (F b) := (hfm b).prodMk hr
  have : IsProbabilityMeasure (gamma.map r) := Measure.isProbabilityMeasure_map hr.aemeasurable
  have hl (b : ℝ) : gamma.map (F b) = (gaussianReal b 1).prod (gamma.map r) := by
    have hf := hfm b
    have hind : IndepFun (fun x : X => x i + b) r gamma := hI.comp (measurable_id.add_const b) measurable_id
    have hx : gamma.map (fun x : X => x i + b) = gaussianReal b 1 := by
      have hp := Measure.map_map (measurable_id.add_const b) (ev i).measurable (μ := gamma)
      rw [(ev i).map_eq] at hp
      exact hp.symm.trans (by simpa using gaussianReal_map_add_const (μ := 0) (v := 1) b)
    rw [← hx]
    have : IsProbabilityMeasure (gamma.map (fun x : X => x i + b)) := Measure.isProbabilityMeasure_map hf.aemeasurable
    symm
    apply Measure.prod_eq
    intro s t hs ht
    rw [Measure.map_apply (hm b) (hs.prod ht), Measure.map_apply hf hs, Measure.map_apply hr ht]
    exact hind.measure_inter_preimage_eq_mul s t hs ht
  let G : ℝ × ({k : ℕ // k ≠ i} → ℝ) → X := fun p k => if h : k ≠ i then p.2 ⟨k, h⟩ else p.1
  have hg : Measurable G := by
    apply measurable_pi_lambda
    intro k
    by_cases h : k ≠ i
    · simpa only [G, dif_pos h, Function.comp_def] using (show Measurable (fun y : {k : ℕ // k ≠ i} → ℝ => y ⟨k,h⟩) from measurable_pi_apply _).comp measurable_snd
    · simpa only [G, dif_neg h] using (measurable_fst : Measurable (fun p : ℝ × ({k : ℕ // k ≠ i} → ℝ) => p.1))
  have hcomp (b : ℝ) : G ∘ F b = move i b := by
    funext x k
    by_cases h : k = i <;> simp [G, F, r, move, h]
  have hzero : move i 0 = id := by funext x k; simp [move]
  have hac : gaussianReal a 1 ≪ gaussianReal 0 1 :=
    (gaussianReal_absolutelyContinuous a (by norm_num)).trans (gaussianReal_absolutelyContinuous' 0 (by norm_num))
  have h := (hac.prod (Measure.AbsolutelyContinuous.refl (gamma.map r))).map hg
  rwa [← hl a, ← hl 0, Measure.map_map hg (hm a), Measure.map_map hg (hm 0), hcomp, hcomp, hzero, Measure.map_id] at h

noncomputable def w (k : ℕ) : ℝ := (1/2)^k
lemma wpos (k : ℕ) : 0 < w k := by unfold w; positivity
noncomputable def M (k : ℕ) : Measure X := ENNReal.ofReal (w k) • (gamma + gamma + gamma.map (move k (d k)) + gamma.map (move k (-d k)))
noncomputable def μ : Measure X := Measure.sum M

noncomputable instance : IsFiniteMeasure μ := by
  constructor
  rw [μ, Measure.sum_apply _ MeasurableSet.univ]
  have hk (k : ℕ) : M k Set.univ = ENNReal.ofReal (4 * w k) := by
    simp only [M, Measure.smul_apply, smul_eq_mul, Measure.add_apply, Measure.map_apply (move_meas _ _) MeasurableSet.univ, Set.preimage_univ, measure_univ]
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
    norm_num [mul_comm]
  simp_rw [hk, w]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)).mul_left 4)]
  exact ENNReal.ofReal_lt_top

lemma μ_ac : μ ≪ gamma := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [μ, Measure.sum_apply _ hs]
  have hz' (k : ℕ) : M k s = 0 := by simp [M, hz, move_ac _ _ hz]
  simp [hz']

lemma tail : ∀ᵐ x : X ∂gamma, ∀ᶠ k : ℕ in atTop, |x k| < Real.sqrt (k + 1) := by
  let ν := gaussianReal 0 1
  let φ (x : ℝ) : ENNReal := ENNReal.ofReal (|x| ^ 4)
  have hm : Measurable φ := by fun_prop
  have hi : Integrable (fun x : ℝ => |x| ^ 4) ν := by
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp)).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.norm_eq_abs] using h
  have hfin : (∫⁻ x, φ x ∂ν) ≠ ⊤ := by
    exact ne_top_of_le_ne_top hi.hasFiniteIntegral.ne (lintegral_mono fun x => by simp [φ, Real.enorm_eq_ofReal_abs])
  let s (k : ℕ) : Set X := {x | Real.sqrt (k+1) ≤ |x k|}
  have hb (k : ℕ) : gamma (s k) ≤ (∫⁻ x, φ x ∂ν) * ENNReal.ofReal (1 / ((k : ℝ) + 1)^2) := by
    have hz : 0 < (k : ℝ) + 1 := by positivity
    let t : Set ℝ := {t : ℝ | Real.sqrt (k+1) ≤ |t|}
    have htm : MeasurableSet t := measurableSet_le measurable_const continuous_abs.measurable
    change gamma ((fun x : X => x k) ⁻¹' t) ≤ _
    rw [(ev k).measure_preimage htm.nullMeasurableSet]
    let e := ENNReal.ofReal (((k : ℝ)+1)^2)
    have hmark := mul_meas_ge_le_lintegral₀ (μ := ν) hm.aemeasurable e
    have hmono : ν t ≤ ν {t | e ≤ φ t} := by
      apply measure_mono
      intro y hy
      apply ENNReal.ofReal_le_ofReal
      calc
        ((k : ℝ) + 1)^2 = (Real.sqrt (k+1))^4 := by rw [show (4:ℕ) = 2*2 by norm_num, pow_mul, Real.sq_sqrt hz.le]
        _ ≤ |y|^4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy _
    have hp : e ≠ 0 := by dsimp [e]; positivity
    have hpt : e ≠ ⊤ := ENNReal.ofReal_ne_top
    have hh : e * ν t ≤ e * ν {t | e ≤ φ t} := by gcongr
    rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < ((k : ℝ)+1)^2), ENNReal.ofReal_one, one_div, ← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hp) (Or.inl hpt)).mpr (by simpa [mul_comm] using hh.trans hmark)
  have hs : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)^2) 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have hl : (∑' k, gamma (s k)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
    exact ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top
  simpa [s, not_le] using (ae_eventually_notMem hl)

noncomputable def bit (a x : ℝ) : ℤ := if ⌊x / a + 1 / 2⌋ % 2 = 0 then 1 else -1
lemma bit_meas (a : ℝ) : Measurable (bit a) := by
  unfold bit
  have h : Measurable (fun x : ℝ => ⌊x / a + 1 / 2⌋ % 2) := by fun_prop
  exact Measurable.ite (h (measurableSet_singleton 0)) measurable_const measurable_const
lemma bit_add (a x : ℝ) (ha : a ≠ 0) : bit a (x + a) = -bit a x := by
  have hs : (x + a) / a + 1 / 2 = (x / a + 1 / 2) + (1 : ℤ) := by
    push_cast
    rw [add_div, div_self ha]
    ring
  unfold bit
  rw [hs, Int.floor_add_intCast]
  rcases show ⌊x / a + 1 / 2⌋ % 2 = 0 ∨ ⌊x / a + 1 / 2⌋ % 2 = 1 by omega with h | h
  · have h' : (⌊x / a + 1 / 2⌋ + 1) % 2 ≠ 0 := by omega
    rw [if_neg h', if_pos h]
  · have h' : (⌊x / a + 1 / 2⌋ + 1) % 2 = 0 := by omega
    rw [if_pos h', if_neg (by omega)]
    norm_num
lemma bit_center (a x : ℝ) (ha : 0 < a) (hx : |x| < a / 2) : bit a x = 1 := by
  have h₁ : 0 ≤ x / a + 1 / 2 := by
    have q : -1 / 2 < x / a := (lt_div_iff₀ ha).mpr (by linarith [(abs_lt.mp hx).1])
    linarith
  have h₂ : x / a + 1 / 2 < 1 := by
    have q : x / a < 1 / 2 := (div_lt_iff₀ ha).mpr (by linarith [(abs_lt.mp hx).2])
    linarith
  unfold bit
  rw [Int.floor_eq_zero_iff.mpr ⟨h₁, h₂⟩]
  norm_num
noncomputable def pref (n : ℕ) (x : X) : ℤ := ∏ k ∈ Finset.range n, bit (d k) (x k)
def P (s : ℤ) : Set X := {x | ∀ᶠ n : ℕ in atTop, pref n x = s}
lemma P_meas (s : ℤ) : MeasurableSet (P s) := by
  have h : P s = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {x | pref n x = s} := by
    ext x
    simp [P, eventually_atTop]
  rw [h]
  refine MeasurableSet.iUnion (fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_)
  exact (Finset.measurable_fun_prod _ (fun k _ => (bit_meas _).comp (measurable_pi_apply k))) (measurableSet_singleton s)
lemma P_disj : Disjoint (P 1) (P (-1)) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨n, hn, hn'⟩ := (hx.and hy).exists
  omega
lemma P_move (i : ℕ) (x : X) (s : ℤ) : move i (d i) x ∈ P s ↔ x ∈ P (-s) := by
  have he : ∀ᶠ n in atTop, pref n (move i (d i) x) = -pref n x := by
    filter_upwards [eventually_gt_atTop i] with n hn
    have hn' : i ∈ Finset.range n := Finset.mem_range.mpr hn
    unfold pref
    rw [← Finset.mul_prod_erase _ _ hn', ← Finset.mul_prod_erase _ (fun k => bit (d k) (x k)) hn']
    have eqprod : (∏ k ∈ (Finset.range n).erase i, bit (d k) (move i (d i) x k)) = ∏ k ∈ (Finset.range n).erase i, bit (d k) (x k) := by
      apply Finset.prod_congr rfl
      intro k hk
      simp [move, (Finset.mem_erase.mp hk).1]
    rw [eqprod]
    simp [move, bit_add _ _ (dpos i).ne', neg_mul]
  change (∀ᶠ n in atTop, pref n (move i (d i) x) = s) ↔ ∀ᶠ n in atTop, pref n x = -s
  constructor <;> intro h <;> filter_upwards [he, h] with n ha hb <;> omega
lemma P_cover : ∀ᵐ x ∂gamma, x ∈ P 1 ∪ P (-1) := by
  filter_upwards [tail] with x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx
  have he (k : ℕ) (hk : N ≤ k) : bit (d k) (x k) = 1 := by
    apply bit_center _ _ (dpos k)
    have h := hN k hk
    dsimp [d]
    linarith [Real.sqrt_nonneg ((k : ℝ) + 1)]
  have hh (t : ℕ) : pref (N+t) x = pref N x := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.add_succ, pref, Finset.prod_range_succ, he _ (by omega), mul_one]
      exact ih
  have hsq (n : ℕ) : pref n x * pref n x = 1 := by
    induction n with
    | zero => simp [pref]
    | succ n ih =>
      rw [show pref n.succ x = pref n x * bit (d n) (x n) from Finset.prod_range_succ _ _]
      unfold bit
      split <;> simpa using ih
  have hv : pref N x = 1 ∨ pref N x = -1 := by
    have h := hsq N
    have h' : (pref N x - 1) * (pref N x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h' with h' | h' <;> omega
  have ht : ∀ᶠ n in atTop, pref n x = pref N x := eventually_atTop.mpr ⟨N, fun n hn => by simpa [Nat.add_sub_of_le hn] using hh (n-N)⟩
  rcases hv with h | h <;> rw [h] at ht
  · exact Or.inl ht
  · exact Or.inr ht

lemma translate_meas (h : H) : Measurable (fun x : X => x + h.val) := measurable_pi_lambda _ fun _ => (measurable_pi_apply _).add_const _
lemma move_comm (i : ℕ) (a : ℝ) (h : H) (x : X) : move i a x + h.val = move i a (x + h.val) := by
  funext k
  simp only [Pi.add_apply, move]
  ring
lemma move_neg (i : ℕ) (a : ℝ) (x : X) : move i a (move i (-a) x) = x := by
  funext k
  by_cases h : k = i <;> simp [move, h]
lemma cancel (h : H) : μ ((fun x : X => x + h.val) ⁻¹' P 1) = μ ((fun x : X => x + h.val) ⁻¹' P (-1)) := by
  let T (s : ℤ) := (fun x : X => x + h.val) ⁻¹' P s
  have hs (s : ℤ) : MeasurableSet (T s) := translate_meas h (P_meas s)
  have hp (i : ℕ) (s : ℤ) : move i (d i) ⁻¹' T s = T (-s) := by
    ext x
    change move i (d i) x + h.val ∈ P s ↔ x + h.val ∈ P (-s)
    rw [move_comm, P_move]
  have hn (i : ℕ) (s : ℤ) : move i (-d i) ⁻¹' T s = T (-s) := by
    ext x
    change move i (-d i) x + h.val ∈ P s ↔ x + h.val ∈ P (-s)
    rw [move_comm]
    simpa [move_neg] using (P_move i (move i (-d i) (x + h.val)) (-s)).symm
  change μ (T 1) = μ (T (-1))
  rw [μ, Measure.sum_apply _ (hs _), Measure.sum_apply _ (hs _)]
  congr 1
  funext i
  simp only [M, Measure.smul_apply, smul_eq_mul, Measure.add_apply, Measure.map_apply (move_meas _ _) (hs _), hp, hn, neg_neg]
  congr 1
  abel

lemma jd (ν : Measure X) [IsFiniteMeasure ν] :
    ν.toSignedMeasure.toJordanDecomposition = { posPart := ν, negPart := 0, mutuallySingular := by simp } := by
  apply SignedMeasure.toJordanDecomposition_eq
  simp [JordanDecomposition.toSignedMeasure]

lemma tv_measure (ν : Measure X) [IsFiniteMeasure ν] : ν.toSignedMeasure.totalVariation = ν := by
  simp [SignedMeasure.totalVariation, jd]

lemma eval_bound (s : Set X) (hs : MeasurableSet s) (ν : SignedMeasure X) : |ν s| ≤ tv ν := by
  rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real ν hs, tv, SignedMeasure.totalVariation, measureReal_add_apply]
  have h₁ := measureReal_mono (μ := ν.toJordanDecomposition.posPart) (Set.subset_univ s)
  have h₂ := measureReal_mono (μ := ν.toJordanDecomposition.negPart) (Set.subset_univ s)
  exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := ν.toJordanDecomposition.posPart) (s := s)], by linarith [measureReal_nonneg (μ := ν.toJordanDecomposition.negPart) (s := s)]⟩

noncomputable def L : SignedMeasure X →ₗ[ℝ] ℝ where
  toFun ν := ν (P 1) - ν (P (-1))
  map_add' a b := by simp only [VectorMeasure.add_apply]; abel
  map_smul' c a := by simp [mul_sub]

lemma L_span {ρ : SignedMeasure X} (hρ : ρ ∈ shiftedSpan μ.toSignedMeasure) : L ρ = 0 := by
  apply (show shiftedSpan μ.toSignedMeasure ≤ L.ker from Submodule.span_le.mpr ?_) hρ
  rintro _ ⟨h, rfl⟩
  change (OMA.S_mo_200488.translate h μ.toSignedMeasure) (P 1) - (OMA.S_mo_200488.translate h μ.toSignedMeasure) (P (-1)) = 0
  unfold OMA.S_mo_200488.translate
  rw [VectorMeasure.map_apply _ (translate_meas h) (P_meas _), VectorMeasure.map_apply _ (translate_meas h) (P_meas _),
    Measure.toSignedMeasure_apply_measurable (translate_meas h (P_meas _)), Measure.toSignedMeasure_apply_measurable (translate_meas h (P_meas _))]
  simp [measureReal_def, cancel h]

lemma not_dense : ¬ DenseShifts μ.toSignedMeasure := by
  intro hd
  have hz (s : Set X) : L (gamma.restrict s).toSignedMeasure = 0 := by
    by_contra hne
    let ν := (gamma.restrict s).toSignedMeasure
    have hν : ν.totalVariation ≪ gamma := by
      dsimp [ν]
      rw [tv_measure]
      exact Measure.restrict_le_self.absolutelyContinuous
    obtain ⟨ρ, hρ, hdρ⟩ := hd ν hν (|L ν| / 2) (by positivity)
    have hL : L (ν - ρ) = L ν := by rw [map_sub, L_span hρ, sub_zero]
    have hb : |L (ν - ρ)| ≤ tv (ν - ρ) + tv (ν - ρ) := calc
      _ ≤ |(ν - ρ) (P 1)| + |(ν - ρ) (P (-1))| := by
        change |(ν - ρ) (P 1) - (ν - ρ) (P (-1))| ≤ _
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le ((ν - ρ) (P 1)) (0 : ℝ) ((ν - ρ) (P (-1)))
      _ ≤ _ := add_le_add (eval_bound _ (P_meas 1) _) (eval_bound _ (P_meas (-1)) _)
    rw [hL] at hb
    linarith
  have h₁ : gamma (P 1) = 0 := by
    have h := hz (P 1)
    change (gamma.restrict (P 1)).toSignedMeasure (P 1) - (gamma.restrict (P 1)).toSignedMeasure (P (-1)) = 0 at h
    rw [Measure.toSignedMeasure_apply_measurable (P_meas _), Measure.toSignedMeasure_apply_measurable (P_meas _)] at h
    simp [measureReal_def, Measure.restrict_apply (P_meas _), P_disj.symm.inter_eq] at h
    exact (measureReal_eq_zero_iff (measure_ne_top gamma (P 1))).mp h
  have h₂ : gamma (P (-1)) = 0 := by
    have h := hz (P (-1))
    change (gamma.restrict (P (-1))).toSignedMeasure (P 1) - (gamma.restrict (P (-1))).toSignedMeasure (P (-1)) = 0 at h
    rw [Measure.toSignedMeasure_apply_measurable (P_meas _), Measure.toSignedMeasure_apply_measurable (P_meas _)] at h
    simp [measureReal_def, Measure.restrict_apply (P_meas _), P_disj.inter_eq] at h
    exact (measureReal_eq_zero_iff (measure_ne_top gamma (P (-1)))).mp h
  have hU : gamma (P 1 ∪ P (-1)) = 0 := le_antisymm ((measure_union_le _ _).trans (by simp [h₁, h₂])) zero_le
  have hfull : (P 1 ∪ P (-1) : Set X) =ᵐ[gamma] (Set.univ : Set X) := by
    filter_upwards [P_cover] with x hx
    exact propext (iff_of_true hx (Set.mem_univ x))
  rw [measure_congr hfull, measure_univ] at hU
  exact one_ne_zero hU

def fil : Filtration ℕ (inferInstance : MeasurableSpace X) where
  seq i := ⨆ j : ℕ, ⨆ (_ : j < i), m j
  mono' := fun _ _ hik => iSup_le fun j => iSup_le fun hj => le_iSup_of_le j (le_iSup_of_le (hj.trans_le hik) le_rfl)
  le' _ := iSup_le fun j => iSup_le fun _ => mle j
lemma fil_indep (i : ℕ) : Indep (m i) (fil i) gamma := by
  let S : Set ℕ := {i}
  let T : Set ℕ := Set.Iio i
  have hd : Disjoint S T := by simp [S, T]
  have hi := indep_iSup_of_disjoint mle (show iIndep m gamma from ev_indep) hd
  have h1 : m i ≤ ⨆ k ∈ S, m k := le_iSup_of_le i (le_iSup_of_le (by simp [S]) le_rfl)
  intro s t hs ht
  exact hi s t (h1 _ hs) ht
noncomputable def S (ξ : H) (i : ℕ) (x : X) : ℝ := ∑ j ∈ Finset.range i, x j * ξ.val j
lemma sum_bound (ξ : H) (s : Finset ℕ) : ∑ j ∈ s, (ξ.val j)^2 ≤ (hNorm ξ)^2 := by
  rw [hNorm, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  exact ξ.property.sum_le_tsum s (fun _ _ => sq_nonneg _)
lemma hmom (i : ℕ) : (∫ x : X, x i ∂gamma) = 0 := by
  rw [← integral_id_gaussianReal (μ := 0) (v := 1), ← (ev i).map_eq]
  exact (integral_map (ev i).measurable.aemeasurable (f := id) aestronglyMeasurable_id).symm
lemma hlp (i : ℕ) : MemLp (fun x : X => x i) 2 gamma :=
  (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving (ev i)
lemma hvar (i : ℕ) : Var[fun x : X => x i; gamma] = 1 := by
  have hv := variance_map (X := id) (μ := gamma) measurable_id.aemeasurable (ev i).measurable.aemeasurable
  simpa [(ev i).map_eq] using hv.symm
lemma pair_tendsto (ξ : H) : ∀ᵐ x ∂gamma, Tendsto (fun n => S ξ n x) atTop (𝓝 (pairing x ξ)) := by
  let Y (i : ℕ) (x : X) := x i * ξ.val i
  have hY (i : ℕ) : MemLp (Y i) 2 gamma := (hlp i).mul_const _
  have hYm (i : ℕ) : (∫ x, Y i x ∂gamma) = 0 := by
    simp [Y, integral_mul_const, hmom]
  have hSY (i : ℕ) : S ξ i = ∑ j ∈ Finset.range i, Y j := by
    funext x
    simp [S, Y, Finset.sum_apply]
  have hSp (i : ℕ) : MemLp (S ξ i) 2 gamma := by
    rw [hSY]
    exact memLp_finsetSum' _ (fun j _ => hY j)
  have hSi (i : ℕ) : Integrable (S ξ i) gamma := (hSp i).integrable (by norm_num)
  have hmart : Martingale (S ξ) fil gamma := by
    refine martingale_of_condExp_sub_eq_zero_nat ?_ hSi ?_
    · intro i
      apply Measurable.stronglyMeasurable
      apply Finset.measurable_fun_sum
      intro j hj
      exact (measurable_iff_comap_le.mpr (show m j ≤ fil i from le_iSup_of_le j (le_iSup_of_le (Finset.mem_range.mp hj) le_rfl))).mul_const _
    · intro i
      have he : S ξ (i+1) - S ξ i = Y i := by
        funext x
        simp [S, Finset.sum_range_succ, Y]
      rw [he]
      have hme : @Measurable X ℝ (m i) _ (Y i) := (measurable_iff_comap_le.mpr le_rfl : @Measurable X ℝ (m i) _ (fun x => x i)).mul_const _
      change _ =ᵐ[gamma] fun _ => (0 : ℝ)
      simpa [hYm] using condExp_indep_eq (mle i) (fil.le i) hme.stronglyMeasurable (fil_indep i)
  have hsecond (i : ℕ) : (∫ x, (S ξ i x)^2 ∂gamma) = ∑ j ∈ Finset.range i, (ξ.val j)^2 := by
    have hmean : (∫ x, S ξ i x ∂gamma) = 0 := by
      unfold S
      rw [integral_finsetSum _ (fun j _ => (hY j).integrable (by norm_num))]
      exact Finset.sum_eq_zero (fun j _ => hYm j)
    have h := variance_eq_sub (hSp i)
    rw [hmean, zero_pow (by norm_num), sub_zero] at h
    change Var[S ξ i; gamma] = (∫ x, (S ξ i x)^2 ∂gamma) at h
    rw [← h, hSY, IndepFun.variance_sum (fun j _ => hY j)]
    · apply Finset.sum_congr rfl
      intro j hj
      simp [Y, variance_mul_const, hvar]
    · intro j hj k hk hjk
      exact (ev_indep.indepFun hjk).comp (measurable_id.mul_const _) (measurable_id.mul_const _)
  let R : ℝ≥0 := ⟨1 + (hNorm ξ)^2, by positivity⟩
  have hb (i : ℕ) : eLpNorm (S ξ i) 1 gamma ≤ (R : ENNReal) := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hSi i), ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    change (∫ x, ‖S ξ i x‖ ∂gamma) ≤ 1 + (hNorm ξ)^2
    have hsq : Integrable (fun x => (S ξ i x)^2) gamma := by
      simpa [Real.norm_eq_abs, sq_abs] using (hSp i).integrable_norm_rpow (by norm_num) (by norm_num)
    calc
      _ ≤ ∫ x, (1 : ℝ) + (S ξ i x)^2 ∂gamma :=
        integral_mono (hSi i).norm ((integrable_const 1).add hsq) fun x => by
          rw [Real.norm_eq_abs]
          nlinarith [sq_abs (S ξ i x), sq_nonneg (|S ξ i x| - 1)]
      _ ≤ _ := by
        rw [integral_add (integrable_const 1) hsq, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, hsecond]
        linarith [sum_bound ξ (Finset.range i)]
  filter_upwards [hmart.submartingale.exists_ae_tendsto_of_bdd hb] with x hx
  obtain ⟨c, hc⟩ := hx
  have he : pairing x ξ = c := tendsto_nhds_unique (tendsto_nhds_limUnder ⟨c, hc⟩) hc
  rwa [he]

noncomputable def E (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))
lemma Enorm (t : ℝ) : ‖E t‖ = 1 := by simp [E, Complex.norm_exp, Complex.mul_re]
lemma Eadd (s t : ℝ) : E (s+t) = E s * E t := by simp only [E, Complex.ofReal_add, mul_add, Complex.exp_add]
lemma Emeas : Continuous E := by unfold E; fun_prop
lemma Ere (t : ℝ) : (E t).re = Real.cos t := by simp [E, Complex.exp_re, Complex.mul_re, Complex.mul_im]
lemma singleChar (t : ℝ) : (∫ x, E (x*t) ∂gaussianReal 0 1) = (Real.exp (-t^2/2) : ℂ) := by
  rw [Complex.ofReal_exp]
  convert charFun_gaussianReal (μ := 0) (v := 1) t using 1
  · unfold charFun E
    congr 1
    funext x
    simp only [RCLike.inner_apply, RCLike.conj_to_real, Complex.ofReal_mul]
    ring
  · push_cast
    congr 1
    ring
noncomputable def K (ξ : H) (s : Finset ℕ) (x : X) : ℂ := E (∑ k ∈ s, x k * ξ.val k)
lemma Km (ξ : H) (s : Finset ℕ) : Measurable (K ξ s) :=
  Emeas.measurable.comp (Finset.measurable_fun_sum _ (fun k _ => (measurable_pi_apply k).mul_const _))
lemma finiteChar (ξ : H) (s : Finset ℕ) :
    (∫ x, K ξ s x ∂gamma) = (Real.exp (-(∑ k ∈ s, (ξ.val k)^2) / 2) : ℂ) := by
  classical
  have hprod (x : X) : ∀ s : Finset ℕ, E (∑ k ∈ s, x k * ξ.val k) = ∏ k ∈ s, E (x k * ξ.val k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [E]
    | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Eadd, ih]
  let f : (s → ℝ) → ℂ := fun x => ∏ k : s, E (x k * ξ.val k)
  have hf : Measurable f := Finset.measurable_fun_prod _ (fun k _ => Emeas.measurable.comp ((measurable_pi_apply k).mul_const _))
  have hh (x : X) : K ξ s x = f (s.restrict x) := by
    rw [K, hprod]
    exact (Finset.prod_coe_sort s (fun k => E (x k * ξ.val k))).symm
  simp_rw [hh]
  rw [gamma, integral_restrict_infinitePi _ hf.aestronglyMeasurable]
  change (∫ x, ∏ k : s, E (x k * ξ.val k) ∂Measure.pi (fun _ : s => gaussianReal 0 1)) = _
  rw [integral_fintype_prod_eq_prod (μ := fun _ : s => gaussianReal 0 1) (fun (k : s) (x : ℝ) => E (x * ξ.val k))]
  simp_rw [singleChar]
  rw [Finset.prod_coe_sort s (fun k => (Real.exp (-(ξ.val k)^2/2) : ℂ)), ← Complex.ofReal_prod, ← Real.exp_sum]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
lemma moveK (ξ : H) (s : Finset ℕ) (i : ℕ) (a : ℝ) (x : X) :
    K ξ s (move i a x) = E (if i ∈ s then a * ξ.val i else 0) * K ξ s x := by
  unfold K move
  simp only [add_mul, Finset.sum_add_distrib, Eadd]
  rw [mul_comm]
  congr 2
  simp [ite_mul, Finset.sum_ite_eq']
lemma shiftInt (ξ : H) (s : Finset ℕ) (i : ℕ) (a : ℝ) :
    (∫ x, K ξ s x ∂gamma.map (move i a)) = E (if i ∈ s then a * ξ.val i else 0) * ∫ x, K ξ s x ∂gamma := by
  rw [integral_map (move_meas i a).aemeasurable (Km ξ s).aestronglyMeasurable]
  simp_rw [moveK]
  rw [integral_const_mul]
lemma Ki (ξ : H) (s : Finset ℕ) (ν : Measure X) [IsFiniteMeasure ν] : Integrable (K ξ s) ν :=
  Integrable.of_bound (Km ξ s).aestronglyMeasurable 1 (ae_of_all _ fun _ => (Enorm _).le)
lemma compInt (ξ : H) (s : Finset ℕ) (i : ℕ) :
    (∫ x, K ξ s x ∂M i).re = w i * (Real.exp (-(∑ k ∈ s, (ξ.val k)^2) / 2)) * (2 + 2 * Real.cos (if i ∈ s then d i * ξ.val i else 0)) := by
  let hi := Ki ξ s gamma
  have hm (a : ℝ) : Integrable (K ξ s) (gamma.map (move i a)) := by
    have : IsProbabilityMeasure (gamma.map (move i a)) := Measure.isProbabilityMeasure_map (move_meas _ _).aemeasurable
    exact Ki ξ s _
  rw [M, integral_smul_measure, ENNReal.toReal_ofReal (wpos _).le,
    integral_add_measure ((hi.add_measure hi).add_measure (hm _)) (hm _),
    integral_add_measure (hi.add_measure hi) (hm _), integral_add_measure hi hi,
    shiftInt, shiftInt, finiteChar]
  have hneg : (if i ∈ s then -d i * ξ.val i else 0) = -(if i ∈ s then d i * ξ.val i else 0) := by split <;> simp_all
  rw [hneg]
  simp only [Complex.real_smul, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Ere, Real.cos_neg, zero_add, add_zero]
  ring
lemma smallCoord (c : ℝ) : ∃ N : ℕ, ∀ (ξ : H), hNorm ξ ≤ c → 0 < c → ∃ k < N, |d k * ξ.val k| < 1 := by
  have hnot : ¬ Summable (fun k : ℕ => (1 : ℝ) / (16 * ((k : ℝ) + 1))) := by
    intro h
    have h' := h.mul_left 16
    have he (k : ℕ) : 16 * (1 / (16 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) := by
      have hh : 0 < (k : ℝ) + 1 := by positivity
      field_simp
    simp_rw [he] at h'
    have h0 := (summable_nat_add_iff (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)^1) 1).mp (by simpa only [Nat.cast_add, Nat.cast_one, pow_one] using h')
    have := Real.summable_one_div_nat_pow.mp h0
    omega
  obtain ⟨N, hN⟩ : ∃ N : ℕ, c^2 < ∑ k ∈ Finset.range N, (1 : ℝ) / (16 * ((k : ℝ) + 1)) := by
    by_contra! h
    exact hnot (summable_of_sum_range_le (fun _ => by positivity) h)
  refine ⟨N, fun ξ hξ hc => ?_⟩
  by_contra! hn
  have hb (k : ℕ) (hk : k ∈ Finset.range N) : 1 / (16 * ((k : ℝ) + 1)) ≤ (ξ.val k)^2 := by
    have hq := hn k (Finset.mem_range.mp hk)
    have hs : 1 ≤ (d k * ξ.val k)^2 := by nlinarith [sq_abs (d k * ξ.val k)]
    rw [d, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hs
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [show (4 : ℝ)^2 = 16 by norm_num, mul_comm ((ξ.val k)^2)] using hs
  have hle := (Finset.sum_le_sum hb).trans (sum_bound ξ (Finset.range N))
  have hn0 : 0 ≤ hNorm ξ := Real.sqrt_nonneg _
  nlinarith
lemma lower (c : ℝ) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ ξ : H, hNorm ξ ≤ c → b ≤ ‖∫ x, character ξ x ∂μ‖ := by
  obtain ⟨N,hN⟩ := smallCoord c
  let b := w N * Real.exp (-c^2/2) * 2
  refine ⟨b, by dsimp [b]; positivity [wpos N], fun ξ hξ => ?_⟩
  obtain ⟨i, hiN, hsmall⟩ := hN ξ hξ hc
  have hw : w N ≤ w i := by
    unfold w
    rw [← Nat.add_sub_of_le hiN.le, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hf (s : Finset ℕ) : b ≤ (∫ x, K ξ s x ∂μ).re := by
    have hs := (hasSum_integral_measure (μ := M) (Ki ξ s μ)).map Complex.reCLM Complex.reCLM.continuous
    change HasSum (fun j => (∫ x, K ξ s x ∂M j).re) (∫ x, K ξ s x ∂μ).re at hs
    have hnon (j : ℕ) : 0 ≤ (∫ x, K ξ s x ∂M j).re := by
      rw [compInt]
      have hh := Real.neg_one_le_cos (if j ∈ s then d j * ξ.val j else 0)
      exact mul_nonneg (mul_nonneg (wpos _).le (Real.exp_pos _).le) (by linarith)
    refine le_trans ?_ ((hs.summable.le_tsum i (fun j _ => hnon j)).trans_eq hs.tsum_eq)
    rw [compInt]
    have hn0 : 0 ≤ hNorm ξ := Real.sqrt_nonneg _
    have hsq : ∑ k ∈ s, (ξ.val k)^2 ≤ c^2 := (sum_bound ξ s).trans (by nlinarith)
    have he : Real.exp (-c^2/2) ≤ Real.exp (-(∑ k ∈ s, (ξ.val k)^2)/2) := Real.exp_le_exp.mpr (by linarith)
    have habs : |if i ∈ s then d i * ξ.val i else 0| < 1 := by
      split
      · exact hsmall
      · norm_num
    have hcos : 0 ≤ Real.cos (if i ∈ s then d i * ξ.val i else 0) := by
      apply Real.cos_nonneg_of_mem_Icc
      have hp := Real.pi_gt_three
      exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
    dsimp [b]
    exact mul_le_mul (mul_le_mul hw he (Real.exp_pos _).le (wpos _).le) (by linarith) (by norm_num) (by positivity [wpos i])
  have ht : Tendsto (fun n => ∫ x, K ξ (Finset.range n) x ∂μ) atTop (𝓝 (∫ x, character ξ x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun _ => (Km ξ _).aestronglyMeasurable
    · exact integrable_const 1
    · exact fun _ => ae_of_all _ fun _ => (Enorm _).le
    · filter_upwards [μ_ac.ae_le (pair_tendsto ξ)] with x hx
      exact (Emeas.tendsto _).comp hx
  have hl := ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht) (Eventually.of_forall fun n => hf (Finset.range n))
  exact hl.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

lemma uniform : UniformNonvanishing μ.toSignedMeasure := by
  intro c hc
  obtain ⟨b, hb, h⟩ := lower c hc
  refine ⟨b, hb, fun ξ hξ => ?_⟩
  unfold OMA.S_mo_200488.fourier
  rw [jd]
  simpa using h ξ hξ

end OMA.Wiener

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200488.main) := by
  intro h
  exact OMA.Wiener.not_dense ((h OMA.Wiener.μ.toSignedMeasure (by rw [OMA.Wiener.tv_measure]; exact OMA.Wiener.μ_ac)).mpr OMA.Wiener.uniform)
