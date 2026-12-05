import OMAStatements.S_mo_112102

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace OMA.S_mo_112102

abbrev Dig := ℕ → Fin 2
abbrev Sample := (ℕ × ℕ) → Fin 2
noncomputable def coin : Measure (Fin 2) := (PMF.uniformOfFintype (Fin 2)).toMeasure
noncomputable instance : IsProbabilityMeasure coin := by unfold coin; infer_instance
noncomputable def fair : Measure Dig := Measure.infinitePi (fun _ => coin)
noncomputable instance : IsProbabilityMeasure fair := by unfold fair; infer_instance
noncomputable def sample : Measure Sample := Measure.infinitePi (fun _ => coin)
noncomputable instance : IsProbabilityMeasure sample := by unfold sample; infer_instance
noncomputable def unitVol : Measure ℝ := volume.restrict (Ico 0 1)
noncomputable instance : IsProbabilityMeasure unitVol := ⟨by simp [unitVol, Real.volume_Ico]⟩

-- Each dyadic cell has its own bit, complemented on the second half of the cell.
noncomputable def cell (n : ℕ) (t : ℝ) : ℕ := ⌊t * (2 : ℝ)^n⌋₊
noncomputable def phase (t : ℝ) (n : ℕ) : Fin 2 := t.digits 2 n
noncomputable def bits (t : ℝ) (ω : Sample) (n : ℕ) : Fin 2 := ω (n, cell n t) + phase t n
noncomputable def proc (t : ℝ) (ω : Sample) : ℝ := if t = 0 then 0 else Real.ofDigits (bits t ω)

def num (a : Dig) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * num a n + (a n).val

lemma num_lt (a : Dig) (n : ℕ) : num a n < 2^n := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    rw [num, pow_succ]
    have := (a n).isLt
    omega

lemma cell_def (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    cell n t = k ↔ t ∈ Ico ((k : ℝ)/(2^n)) ((k+1 : ℝ)/(2^n)) := by
  rw [cell, Nat.floor_eq_iff (by positivity : 0 ≤ t * (2 : ℝ)^n)]
  simp only [mem_Ico, div_le_iff₀ (by positivity : (0 : ℝ) < 2^n),
    lt_div_iff₀ (by positivity : (0 : ℝ) < 2^n)]

lemma cell_succ_div (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : cell (n+1) t / 2 = cell n t := by
  have h := (cell_def (n+1) ht _).mp rfl
  symm
  apply (cell_def n ht _).mpr
  have hp : 0 < (2 : ℝ)^n := by positivity
  have hp' : 0 < (2 : ℝ)^(n+1) := by positivity
  obtain ⟨h₁,h₂⟩ := h
  rw [div_le_iff₀ hp'] at h₁
  rw [lt_div_iff₀ hp'] at h₂
  constructor
  · rw [div_le_iff₀ hp]
    have hh : (2 * (cell (n+1) t / 2) : ℕ) ≤ cell (n+1) t := by omega
    have hr : (2 : ℝ) * ↑(cell (n+1) t / 2) ≤ ↑(cell (n+1) t) := by exact_mod_cast hh
    rw [pow_succ] at h₁
    linarith
  · rw [lt_div_iff₀ hp]
    have hh : cell (n+1) t + 1 ≤ (2 * (cell (n+1) t / 2) + 2 : ℕ) := by omega
    have hr : (↑(cell (n+1) t) : ℝ) + 1 ≤ 2 * ↑(cell (n+1) t / 2) + 2 := by exact_mod_cast hh
    rw [pow_succ] at h₂
    linarith

lemma phase_val (t : ℝ) (n : ℕ) : (phase t n).val = cell (n+1) t % 2 := rfl

lemma cell_num (a : Dig) (n : ℕ) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    cell n t = num a n ↔ ∀ i < n, phase t i = a i := by
  induction n with
  | zero =>
    have h : cell 0 t = 0 := (cell_def 0 ht.1 0).mpr (by simpa using ht)
    simp [num, h]
  | succ n ih =>
    have hc := cell_succ_div n ht.1
    have hp := phase_val t n
    have hlt := (a n).isLt
    constructor
    · intro h i hi
      rw [num] at h
      by_cases e : i = n
      · subst i
        apply Fin.ext
        omega
      · apply ih.mp _ i (by omega)
        omega
    · intro h
      have he : (phase t n).val = (a n).val := congrArg Fin.val (h n (by omega))
      have hm := ih.mpr (fun i hi => h i (by omega))
      rw [num]
      omega

lemma cell_mono (n : ℕ) : Monotone (cell n) := by
  intro s t h
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right h (by positivity))

lemma cell_far {s t : ℝ} (hs : 0 ≤ s) (h : s < t) :
    ∃ N, ∀ n ≥ N, cell n s ≠ cell n t := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((t - s)⁻¹) (by norm_num : (1:ℝ) < 2)
  have hpos : 0 < t - s := sub_pos.mpr h
  refine ⟨N, fun n hn he => ?_⟩
  have hn' : (t - s)⁻¹ < (2:ℝ)^n := hN.trans_le (pow_le_pow_right₀ (by norm_num) hn)
  have hr : 1 / (2:ℝ)^n < t - s := by
    rw [one_div, inv_lt_comm₀ (by positivity) hpos]
    exact hn'
  have hl := ((cell_def n hs (cell n s)).mp rfl).1
  have hu := ((cell_def n (hs.trans h.le) (cell n s)).mp he.symm).2
  rw [add_div] at hu
  linarith

lemma measurable_phase (n : ℕ) : Measurable (fun t => phase t n) := by
  unfold phase Real.digits
  fun_prop
lemma mph : Measurable phase := measurable_pi_lambda _ measurable_phase
lemma coin_one (a : Fin 2) : coin {a} = (2 : ℝ≥0∞)⁻¹ := by simp [coin, PMF.uniformOfFintype_apply]

lemma prefix_set (N : ℕ) (a : Dig) :
    {t : ℝ | ∀ i < N, phase t i = a i} ∩ Ico 0 1 =
      Ico ((num a N : ℝ)/2^N) ((num a N+1 : ℝ)/2^N) := by
  have ha : Ico ((num a N : ℝ)/2^N) ((num a N+1 : ℝ)/2^N) ⊆ Ico (0:ℝ) 1 := by
    intro t ht
    refine ⟨(by positivity : (0:ℝ) ≤ (num a N : ℝ)/2^N).trans ht.1, ht.2.trans_le ?_⟩
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^N), one_mul]
    exact_mod_cast (Nat.succ_le_of_lt (num_lt a N))
  ext t
  exact ⟨fun ⟨h, ht⟩ => (cell_def N ht.1 _).mp ((cell_num a N ht).mpr h),
    fun h => ⟨(cell_num a N (ha h)).mp ((cell_def N (ha h).1 _).mpr h), ha h⟩⟩

lemma unitVol_prefix (N : ℕ) (a : Dig) :
    unitVol {t | ∀ i < N, phase t i = a i} = (2 : ℝ≥0∞)⁻¹ ^ N := by
  have hm : MeasurableSet {t | ∀ i < N, phase t i = a i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (measurableSet_singleton (a i)).preimage (measurable_phase i)
  rw [unitVol, Measure.restrict_apply hm, prefix_set, Real.volume_Ico, ← sub_div]
  simp [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.inv_pow]

lemma fair_prefix (N : ℕ) (a : Dig) :
    fair {b | ∀ i < N, b i = a i} = (2 : ℝ≥0∞)⁻¹ ^ N := by
  have he : {b : Dig | ∀ i < N, b i = a i} = ((↑(Finset.range N) : Set ℕ).pi (fun i => {a i})) := by
    ext b
    simp [Set.mem_pi]
  rw [he, fair, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (a i))]
  simp [coin_one]

lemma fair_eq : Measure.map phase unitVol = fair := by
  apply Measure.eq_infinitePi
  intro s t ht
  let N := s.sup id + 1
  let take : Dig → Fin N → Fin 2 := fun d i => d i
  have htake : Measurable take := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have he : Measure.map take (Measure.map phase unitVol) = Measure.map take fair := by
    apply Measure.ext_of_singleton
    intro a
    let b : Dig := fun i => if h : i < N then a ⟨i,h⟩ else 0
    have he : take ⁻¹' {a} = {d | ∀ i < N, d i = b i} := by
      ext d
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      constructor
      · intro h i hi
        simpa [take, b, hi] using congrFun h (⟨i,hi⟩ : Fin N)
      · intro h
        funext i
        simpa [take, b, i.isLt] using h i i.isLt
    rw [Measure.map_apply htake (measurableSet_singleton a),
      Measure.map_apply htake (measurableSet_singleton a),
      Measure.map_apply mph ((measurableSet_singleton a).preimage htake), he, fair_prefix]
    exact unitVol_prefix _ _
  let C : Set (Fin N → Fin 2) := {a | ∀ i : Fin N, (i : ℕ) ∈ s → a i ∈ t i}
  have hC : MeasurableSet C := MeasurableSet.of_discrete
  have hset : take ⁻¹' C = ((↑s : Set ℕ).pi t) := by
    ext d
    simp only [mem_preimage, mem_pi, Finset.mem_coe, C, mem_ofPred_eq, take]
    constructor
    · intro h i hi
      exact h ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩ hi
    · intro h i hi
      exact h _ hi
  have he' := congrArg (fun μ : Measure (Fin N → Fin 2) => μ C) he
  simp only [Measure.map_apply htake hC, hset] at he'
  rw [he']
  exact Measure.infinitePi_pi _ fun i _ => ht i

lemma ae_unit : ∀ᵐ x ∂unitVol, x ∈ Ico (0:ℝ) 1 := ae_restrict_mem measurableSet_Ico
lemma of_phase {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : Real.ofDigits (phase x) = x :=
  Real.ofDigits_digits (by decide : 1 < 2) hx
lemma of_map : Measure.map Real.ofDigits fair = unitVol := by
  rw [← fair_eq, Measure.map_map Real.continuous_ofDigits.measurable mph]
  exact (Measure.map_congr (show Real.ofDigits ∘ phase =ᵐ[unitVol] id from
    ae_unit.mono fun x hx => of_phase hx)).trans Measure.map_id
lemma measurable_decode : MeasurableSet {a : Dig | phase (Real.ofDigits a) = a} := by
  simp only [funext_iff, Set.ofPred_forall]
  exact MeasurableSet.iInter fun n => measurableSet_eq_fun
    ((measurable_phase n).comp Real.continuous_ofDigits.measurable) (measurable_pi_apply n)
lemma phase_inv : ∀ᵐ a ∂fair, phase (Real.ofDigits a) = a := by
  rw [← fair_eq]
  apply (ae_map_iff mph.aemeasurable measurable_decode).2
  exact ae_unit.mono fun x hx => by rw [of_phase hx]

lemma map_coin_add (c : Fin 2) : Measure.map (fun a : Fin 2 => a + c) coin = coin := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton a)]
  have he : (fun b : Fin 2 => b + c) ⁻¹' {a} = {a - c} := by
    ext b
    exact eq_sub_iff_add_eq.symm
  rw [he, coin_one, coin_one]

lemma map_bits (t : ℝ) : Measure.map (bits t) sample = fair := by
  have h : Function.Injective (fun n => (n,cell n t)) := fun _ _ h => congrArg Prod.fst h
  let f (d : Dig) (n : ℕ) := d n + phase t n
  have mf : Measurable f := measurable_pi_lambda _ fun i => (measurable_of_countable (fun b : Fin 2 => b + phase t i)).comp (measurable_pi_apply _)
  let pick : Sample → Dig := fun ω n => ω (n,cell n t)
  have mp : Measurable pick := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  change Measure.map (f ∘ pick) sample = fair
  rw [← Measure.map_map mf mp]
  have h' : Measure.map pick sample = fair := Measure.map_infinitePi_infinitePi_of_inj h
  rw [h']
  change Measure.map (fun d : Dig => fun n => d n + phase t n) fair = fair
  rw [fair, Measure.infinitePi_map_pi _ (fun i => measurable_of_countable (fun b : Fin 2 => b + phase t i))]
  simp only [map_coin_add]

noncomputable def mix {I : Type} (p : I → Prop) [DecidablePred p] (z : (I → Fin 2) × (I → Fin 2)) : I → Fin 2 :=
  fun i => if p i then z.1 i else z.2 i
lemma measurable_mix {I : Type} (p : I → Prop) [DecidablePred p] : Measurable (mix p) := by
  apply measurable_pi_lambda
  intro i
  unfold mix
  split
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd
lemma map_mix {I : Type} (p : I → Prop) [DecidablePred p] :
    let μ : Measure (I → Fin 2) := Measure.infinitePi (fun _ => coin)
    Measure.map (mix p) (μ.prod μ) = μ := by
  intro μ
  apply Measure.eq_infinitePi (fun _ => coin)
  intro s t ht
  let u := s.filter p
  let v := s.filter (fun i => ¬p i)
  have hset : mix p ⁻¹' ((↑s : Set I).pi t) = ((↑u : Set I).pi t) ×ˢ ((↑v : Set I).pi t) := by
    ext z
    simp only [mem_preimage, mem_pi, mem_prod, Finset.mem_coe, u, v, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa only [mix, if_pos hi.2] using h i hi.1,
        fun i hi => by simpa only [mix, if_neg hi.2] using h i hi.1⟩
    · rintro ⟨h₁,h₂⟩ i hi
      by_cases h : p i
      · simpa only [mix, if_pos h] using h₁ i ⟨hi,h⟩
      · simpa only [mix, if_neg h] using h₂ i ⟨hi,h⟩
  rw [Measure.map_apply (measurable_mix _) (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hset,
    Measure.prod_prod]
  dsimp only [μ]
  rw [Measure.infinitePi_pi _ (fun i _ => ht i), Measure.infinitePi_pi _ (fun i _ => ht i)]
  exact Finset.prod_filter_mul_prod_filter_not s p _

lemma mix_ac (p : ℕ → Prop) [DecidablePred p] (a : Dig) (N : ℕ)
    (hp : ∀ i, p i → i < N) : Measure.map (fun b => mix p (a,b)) fair ≪ fair := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS h0
  have hm₁ : Measurable (fun b : Dig => mix p (a,b)) :=
    (measurable_mix p).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hm₁ hS]
  have h : ∀ᵐ b ∂fair, b ∉ S := by simpa [ae_iff] using h0
  have he : ∀ᵐ z ∂fair.prod fair, mix p z ∉ S := by
    apply (ae_map_iff (measurable_mix p).aemeasurable hS.compl).1
    rwa [show Measure.map (mix p) (fair.prod fair) = fair from map_mix p]
  have he' := Measure.ae_ae_of_ae_prod he
  let C : Set Dig := {b | ∀ i < N, b i = a i}
  have hn : fair C ≠ 0 := by dsimp only [C]; rw [fair_prefix]; simp
  have hEx : ∃ b ∈ C, ∀ᵐ c ∂fair, mix p (b,c) ∉ S := by
    by_contra! hh
    apply hn
    have hh' : ∀ᵐ b ∂fair, b ∉ C := he'.mono fun b hb hmem => hh b hmem hb
    simpa [ae_iff] using hh'
  obtain ⟨b, hb, hbe⟩ := hEx
  have hs (c : Dig) : mix p (a,c) = mix p (b,c) := by
    funext i
    by_cases hi : p i
    · simp [mix, hi, (hb i (hp i hi)).symm]
    · simp [mix, hi]
  have h' : ∀ᵐ c ∂fair, mix p (a,c) ∉ S := hbe.mono fun c hc => (hs c).symm ▸ hc
  change fair {c | mix p (a,c) ∈ S} = 0
  simpa [ae_iff] using h'

noncomputable def mixTime (t : ℝ) := mix (fun i : ℕ × ℕ => i.2 = cell i.1 t)
def keep (s t : ℝ) (n : ℕ) : Prop := s ≠ 0 ∧ cell n s = cell n t
noncomputable instance (s t : ℝ) : DecidablePred (keep s t) := fun _ => Classical.propDecidable _
noncomputable def stepBits (s t : ℝ) (z : ℝ × Sample) : Dig :=
  mix (keep s t) ((fun n => phase z.1 n - phase s n + phase t n), bits t z.2)
noncomputable def step (s t : ℝ) (z : ℝ × Sample) : ℝ := Real.ofDigits (stepBits s t z)

lemma measurable_bits_at (t : ℝ) : Measurable (bits t) :=
  measurable_pi_lambda _ fun i => (measurable_of_countable (fun b : Fin 2 => b + phase t i)).comp (measurable_pi_apply _)
lemma measurable_stepBits (s t : ℝ) : Measurable (stepBits s t) := by
  apply measurable_pi_lambda
  intro n
  unfold stepBits mix
  split
  · exact (measurable_of_countable (fun b : Fin 2 => b - phase s n + phase t n)).comp
      ((measurable_phase n).comp measurable_fst)
  · exact (measurable_of_countable (fun b : Fin 2 => b + phase t n)).comp
      ((measurable_pi_apply _).comp measurable_snd)
lemma measurable_step (s t : ℝ) : Measurable (step s t) :=
  Real.continuous_ofDigits.measurable.comp (measurable_stepBits s t)
lemma measurable_step_section (s t x : ℝ) : Measurable (fun ω => step s t (x,ω)) :=
  (measurable_step s t).comp (measurable_const.prodMk measurable_id)

noncomputable def kern (s t : ℝ) : Kernel ℝ ℝ where
  toFun x := Measure.map (fun ω => step s t (x,ω)) sample
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [Measure.map_apply (measurable_step_section s t _) hA]
    exact measurable_measure_prodMk_left (hA.preimage (measurable_step s t))
noncomputable instance (s t : ℝ) : IsMarkovKernel (kern s t) :=
  ⟨fun x => Measure.isProbabilityMeasure_map (measurable_step_section s t x).aemeasurable⟩

lemma stepBits_ac {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (x : ℝ) :
    Measure.map (fun ω => stepBits s t (x,ω)) sample ≪ fair := by
  obtain ⟨N,hN⟩ := cell_far hs hst
  let a : Dig := fun n => phase x n - phase s n + phase t n
  let f : Dig → Dig := fun b => mix (keep s t) (a,b)
  have mf : Measurable f := (measurable_mix _).comp (measurable_const.prodMk measurable_id)
  change Measure.map (f ∘ bits t) sample ≪ fair
  rw [← Measure.map_map mf (measurable_bits_at t), map_bits]
  apply mix_ac (keep s t) a N
  intro i hi
  exact lt_of_not_ge fun h => hN i h hi.2

lemma kern_ac {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (x : ℝ) : kern s t x ≪ volume := by
  have hb : Measurable (fun ω => stepBits s t (x,ω)) :=
    (measurable_stepBits s t).comp (measurable_const.prodMk measurable_id)
  change Measure.map (Real.ofDigits ∘ fun ω => stepBits s t (x,ω)) sample ≪ volume
  rw [← Measure.map_map Real.continuous_ofDigits.measurable hb]
  have h := (stepBits_ac hs hst x).map Real.continuous_ofDigits.measurable
  rw [of_map] at h
  exact h.trans Measure.restrict_le_self.absolutelyContinuous

lemma decode_step {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (x : ℝ) :
    ∀ᵐ ω ∂sample, phase (step s t (x,ω)) = stepBits s t (x,ω) := by
  have hb : Measurable (fun ω => stepBits s t (x,ω)) :=
    (measurable_stepBits s t).comp (measurable_const.prodMk measurable_id)
  exact (ae_map_iff hb.aemeasurable measurable_decode).1 ((stepBits_ac hs hst x).ae_le phase_inv)

-- Splicing preserves the product law and exposes exactly the state at the split time.
lemma splice_bits {s v u : ℝ} (hsv : s < v) (hv : 0 < v) (hvu : v ≤ u)
    (x : ℝ) (z : Sample × Sample)
    (hdecode : phase (step s v (x,z.1)) = stepBits s v (x,z.1)) :
    stepBits s u (x,mixTime v z) = stepBits v u (step s v (x,z.1), z.2) := by
  funext n
  by_cases he : cell n v = cell n u
  · have hvu' : keep v u n := ⟨hv.ne',he⟩
    have hk : keep s u n ↔ keep s v n := by simp [keep, he]
    simp only [stepBits, mix, if_pos hvu']
    rw [hdecode]
    by_cases hh : keep s v n
    · simp [stepBits, mix, if_pos (hk.mpr hh), if_pos hh]
    · simp [stepBits, if_neg (mt hk.mp hh), if_neg hh, bits, mixTime, mix, he]
  · have hno : ¬keep s u n := by
      intro h
      exact he (le_antisymm (cell_mono n hvu) (h.2 ▸ cell_mono n hsv.le))
    have hno' : ¬keep v u n := fun h => he h.2
    have hne : cell n u ≠ cell n v := fun h => he h.symm
    simp [stepBits, mix, if_neg hno, if_neg hno', bits, mixTime, if_neg hne]
lemma splice_first (s t x : ℝ) (z : Sample × Sample) :
    step s t (x,mixTime t z) = step s t (x,z.1) := by
  unfold step
  congr 1
  funext n
  simp [stepBits, mix, mixTime, bits]

lemma rectangle_meas (n : ℕ) (t : Fin (n+1) → ℝ) (A : Fin n → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) : Measurable (rectangleMass kern n t A) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [rectangleMass]
    exact (ih _ _ (fun i => hA i.succ)).setLIntegral_kernel (hA 0)

lemma path_mass (n : ℕ) (t : Fin (n+1) → ℝ) (ht : 0 ≤ t 0) (hmono : StrictMono t)
    (A : Fin n → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (x : ℝ) :
    sample {ω | ∀ i : Fin n, step (t 0) (t i.succ) (x,ω) ∈ A i} = rectangleMass kern n t A x := by
  induction n generalizing x with
  | zero => simp [rectangleMass]
  | succ n ih =>
    let s := t 0
    let v := t 1
    have hsv : s < v := hmono Fin.zero_lt_one
    have hv : 0 < v := ht.trans_lt hsv
    let E : Set Sample := {ω | ∀ i : Fin (n+1), step s (t i.succ) (x,ω) ∈ A i}
    have hE : MeasurableSet E := by
      change MeasurableSet {ω | ∀ i : Fin (n+1), step s (t i.succ) (x,ω) ∈ A i}
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => (hA i).preimage (measurable_step_section _ _ _)
    have hmix : Measure.map (mixTime v) (sample.prod sample) = sample := map_mix _
    have hmmix : Measurable (mixTime v) := measurable_mix _
    change sample E = _
    rw [← hmix, Measure.map_apply hmmix hE, Measure.prod_apply (hmmix hE)]
    let F := rectangleMass kern n (fun i => t i.succ) (fun i => A i.succ)
    have mF : Measurable F := rectangle_meas _ _ _ (fun i => hA i.succ)
    change _ = ∫⁻ y in A 0, F y ∂Measure.map (fun ω => step s v (x,ω)) sample
    rw [← lintegral_indicator (hA 0), lintegral_map (mF.indicator (hA 0)) (measurable_step_section s v x)]
    apply lintegral_congr_ae
    filter_upwards [decode_step ht hsv x] with w hw
    let y := step s v (x,w)
    have htail := ih (fun i => t i.succ) hv.le (hmono.comp Fin.strictMono_succ)
      (fun i => A i.succ) (fun i => hA i.succ) y
    classical
    have he : Prod.mk w ⁻¹' (mixTime v ⁻¹' E) =
        if y ∈ A 0 then {ω : Sample | ∀ i : Fin n, step v (t i.succ.succ) (y,ω) ∈ A i.succ} else ∅ := by
      ext w'
      change (∀ i : Fin (n+1), step s (t i.succ) (x,mixTime v (w,w')) ∈ A i) ↔ _
      rw [Fin.forall_fin_succ]
      change (step s v (x,mixTime v (w,w')) ∈ A 0 ∧ _) ↔ _
      rw [splice_first]
      have hx (i : Fin n) :
          step s (t i.succ.succ) (x,mixTime v (w,w')) = step v (t i.succ.succ) (y,w') := by
        have hi : (1 : Fin (n+1+1)) ≤ i.succ.succ := by
          change (1 : Fin (n+1+1)).val ≤ i.succ.succ.val
          simp
        apply congrArg Real.ofDigits
        exact splice_bits hsv hv (hmono.monotone hi) x (w,w') hw
      simp only [hx]
      change (y ∈ A 0 ∧ _) ↔ _
      by_cases hy : y ∈ A 0 <;> simp [hy]
    change sample (Prod.mk w ⁻¹' (mixTime v ⁻¹' E)) = (A 0).indicator F y
    rw [he]
    by_cases hy : y ∈ A 0
    · rw [if_pos hy, indicator_of_mem hy]
      exact htail
    · simp [hy]

lemma measurable_bits (n : ℕ) : Measurable (fun z : ℝ × Sample => bits z.1 z.2 n) := by
  have h (k : ℕ) : MeasurableSet {z : ℝ × Sample | cell n z.1 = k} := by
    apply (measurableSet_singleton k).preimage
    unfold cell
    fun_prop
  have hm : Measurable (fun z : ℝ × Sample => z.2 (n, cell n z.1)) := by
    refine measurable_to_countable' ?_
    intro b
    have he : (fun z : ℝ × Sample => z.2 (n, cell n z.1)) ⁻¹' {b} =
        ⋃ k : ℕ, {z : ℝ × Sample | cell n z.1 = k} ∩ {z | z.2 (n,k) = b} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun hz => ⟨_, rfl, hz⟩, fun ⟨k,hk,hb⟩ => hk ▸ hb⟩
    rw [he]
    exact MeasurableSet.iUnion fun k => (h k).inter ((measurableSet_singleton b).preimage ((measurable_pi_apply _).comp measurable_snd))
  exact (measurable_of_countable (fun p : Fin 2 × Fin 2 => p.1 + p.2)).comp
    (hm.prodMk ((measurable_phase n).comp measurable_fst))
lemma measurable_proc : Measurable (fun z : ℝ × Sample => proc z.1 z.2) :=
  measurable_const.piecewise ((measurableSet_singleton (0 : ℝ)).preimage measurable_fst)
    (Real.continuous_ofDigits.measurable.comp (measurable_pi_lambda _ measurable_bits))
lemma proc_bdd (t : ℝ) (ω : Sample) : ‖proc t ω‖ ≤ 1 := by
  unfold proc
  split
  · simp
  · rw [Real.norm_of_nonneg (Real.ofDigits_nonneg _)]
    exact Real.ofDigits_le_one _
lemma interval_of_bound {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ t, ‖f t‖ ≤ C)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact IntegrableOn.of_bound (by simp [uIoc, Real.volume_Ioc]) hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
lemma proc_integrable (ω : Sample) : IntervalIntegrable (fun t => proc t ω) volume 0 1 :=
  interval_of_bound (measurable_proc.comp (measurable_id.prodMk measurable_const)) 1 (fun t => proc_bdd t ω) 0 1
noncomputable def bitReal (n : ℕ) (ω : Sample) (t : ℝ) : ℝ := ((bits t ω n).val : ℝ)
lemma bit_meas (n : ℕ) (ω : Sample) : Measurable (bitReal n ω) :=
  (measurable_of_countable (fun b : Fin 2 => (b.val : ℝ))).comp
    ((measurable_bits n).comp (measurable_id.prodMk measurable_const))
lemma bit_bound (n : ℕ) (ω : Sample) (t : ℝ) : ‖bitReal n ω t‖ ≤ 1 := by
  have h : (bits t ω n).val ≤ 1 := by have := (bits t ω n).isLt; omega
  simp only [bitReal, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast h
lemma bit_int (n : ℕ) (ω : Sample) : (∫ t in (0:ℝ)..1, bitReal n ω t) = 1/2 := by
  let e (k : ℕ) : ℝ := (k : ℝ) / 2^(n+1)
  let d (k : ℕ) : ℝ := (k : ℝ) / 2^n
  have mono : Monotone e := fun i j h => div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have heven (k : ℕ) : e (2*k) = d k := by
    simp only [e, d, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    ring
  have hval (k : ℕ) (b : Fin 2) (r : ℕ) (hr : r < 2) (hb : ω (n,k) = b) :
      (∫ t in e (2*k+r)..e (2*k+r+1), bitReal n ω t) =
      ((b + (⟨r,hr⟩ : Fin 2)).val : ℝ) * (2^(n+1))⁻¹ := by
    have hle : e (2*k+r) ≤ e (2*k+r+1) := mono (by omega)
    calc
    _ = ∫ _ : ℝ in e (2*k+r)..e (2*k+r+1), ((b + (⟨r,hr⟩ : Fin 2)).val : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hle
      intro t ht
      have ht0 : 0 ≤ t := (by positivity : 0 ≤ e (2*k+r)).trans ht.1.le
      have hc : cell (n+1) t = 2*k+r := (cell_def (n+1) ht0 _).mpr ⟨ht.1.le, by simpa [e] using ht.2⟩
      have hd := cell_succ_div n ht0
      have hco : cell n t = k := by omega
      have hph : phase t n = ⟨r,hr⟩ := by
        apply Fin.ext
        rw [phase_val, hc]
        change (2*k+r) % 2 = r
        omega
      simp [bitReal, bits, hco, hb, hph]
    _ = _ := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul, e, Nat.cast_add, Nat.cast_one]
      ring
  have hblock (k : ℕ) : (∫ t in d k..d (k+1), bitReal n ω t) = (2^(n+1) : ℝ)⁻¹ := by
    rw [← heven, ← heven]
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (interval_of_bound (bit_meas n ω) 1 (bit_bound n ω) (e (2*k)) (e (2*k+1)))
      (interval_of_bound (bit_meas n ω) 1 (bit_bound n ω) (e (2*k+1)) (e (2*(k+1))))
    rw [← hh, show 2*(k+1) = 2*k+1+1 by omega]
    rw [← Nat.add_zero (2*k), hval k _ 0 (by decide) rfl]
    simp only [Nat.add_zero]
    rw [hval k _ 1 (by decide) rfl]
    have hsum (b : Fin 2) : ((b + (0 : Fin 2)).val : ℝ) + ((b + (1 : Fin 2)).val : ℝ) = 1 := by
      fin_cases b <;> norm_num
    have h := hsum (ω (n,k))
    change (((ω (n,k) + (0 : Fin 2)).val : ℝ) * _ + ((ω (n,k) + (1 : Fin 2)).val : ℝ) * _) = _
    rw [← add_mul, h, one_mul]
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (a := d) (n := 2^n) (fun k _ => interval_of_bound (bit_meas n ω) 1 (bit_bound n ω) (d k) (d (k+1)))
  have hzero : d 0 = 0 := by simp [d]
  have hone : d (2^n) = 1 := by simp [d]
  rw [hzero, hone] at hs
  rw [← hs]
  simp only [hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_succ, mul_inv_rev]
  field_simp

lemma proc_integral (ω : Sample) : (∫ t in (0 : ℝ)..1, proc t ω) = 1/2 := by
  have hle : (0:ℝ) ≤ 1 := zero_le_one
  have hgeom (n : ℕ) : (2^(n+1) : ℝ)⁻¹ = (2:ℝ)⁻¹ * (2⁻¹)^n := by
    rw [pow_succ, mul_inv_rev, inv_pow]
  have hs : Summable (fun n : ℕ => (2^(n+1) : ℝ)⁻¹) := by
    simpa only [hgeom] using (summable_geometric_of_norm_lt_one (by norm_num : ‖(2:ℝ)⁻¹‖ < 1)).mul_left ((2:ℝ)⁻¹)
  have hg : (∑' n : ℕ, (2^(n+1) : ℝ)⁻¹) = 1 := by
    simp only [hgeom, tsum_mul_left]
    rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(2:ℝ)⁻¹‖ < 1)]
    norm_num
  rw [intervalIntegral.integral_of_le hle]
  calc
    _ = ∫ t in Ioc (0:ℝ) 1, ∑' n : ℕ, bitReal n ω t * (2^(n+1) : ℝ)⁻¹ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      simp only [proc, if_neg ht.1.ne', Real.ofDigits, Real.ofDigitsTerm, bitReal, Nat.cast_ofNat]
    _ = ∑' n : ℕ, ∫ t in Ioc (0:ℝ) 1, bitReal n ω t * (2^(n+1) : ℝ)⁻¹ := by
      symm
      apply integral_tsum_of_summable_integral_norm
      · intro n
        exact ((interval_of_bound (bit_meas n ω) 1 (bit_bound n ω) 0 1).1).mul_const _
      · refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) ?_ hs
        intro n
        calc
          _ ≤ ∫ _ : ℝ in Ioc (0:ℝ) 1, (2^(n+1) : ℝ)⁻¹ := by
            apply integral_mono_of_nonneg
            · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
            · exact integrable_const _
            · exact Filter.Eventually.of_forall fun t => by
                change ‖bitReal n ω t * (2^(n+1) : ℝ)⁻¹‖ ≤ _
                rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (2^(n+1) : ℝ)⁻¹)]
                exact mul_le_of_le_one_left (by positivity) (bit_bound n ω t)
          _ = _ := by simp
    _ = ∑' n : ℕ, (1/2 : ℝ) * (2^(n+1) : ℝ)⁻¹ := by
      have h (n : ℕ) : (∫ t in Ioc (0:ℝ) 1, bitReal n ω t) = 1/2 :=
        (intervalIntegral.integral_of_le hle).symm.trans (bit_int n ω)
      simp_rw [integral_mul_const, h]
    _ = _ := by rw [tsum_mul_left, hg, mul_one]

noncomputable def dens (y x s t : ℝ) : ℝ≥0∞ := (kern s t x).rnDeriv volume y

lemma proc_realizes : Realizes 1 0 dens sample proc := by
  refine ⟨measurable_proc.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd),
    Filter.Eventually.of_forall (fun ω => by simp [proc]),
    Filter.Eventually.of_forall proc_integrable, kern, ?_, ?_⟩
  · intro s t hs hst ht
    exact ⟨inferInstance, fun x => ⟨Measure.measurable_rnDeriv _ _,
      (Measure.withDensity_rnDeriv_eq _ _ (kern_ac hs hst x)).symm⟩⟩
  · intro n t ht hmono htf A hA
    have he (i : Fin n) (ω : Sample) : proc (t i.succ) ω = step (t 0) (t i.succ) (0,ω) := by
      have hpos : 0 < t i.succ := ht ▸ hmono (Fin.succ_pos i)
      rw [ht]
      unfold proc step stepBits
      simp only [if_neg hpos.ne']
      congr 1
      funext j
      simp [mix, keep]
    simpa only [he] using path_mass n t (ht.ge) hmono A hA 0

lemma proc_realizes_lift {Ω : Type*} [MeasurableSpace Ω] (e : Ω ≃ᵐ Sample) :
    Realizes 1 0 dens (Measure.map e.symm sample) (fun t ω => proc t (e ω)) := by
  obtain ⟨hm,h0,hi,k,hk,hr⟩ := proc_realizes
  refine ⟨hm.comp (measurable_fst.prodMk (e.measurable.comp measurable_snd)),
    Filter.Eventually.of_forall (fun ω => by simp [proc]),
    Filter.Eventually.of_forall (fun ω => proc_integrable (e ω)), k, hk, ?_⟩
  intro n t ht hmono htf A hA
  have hme : MeasurableSet {ω : Ω | ∀ i : Fin n, proc (t i.succ) (e ω) ∈ A i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (hA i).preimage
      (measurable_proc.comp (measurable_const.prodMk e.measurable))
  rw [Measure.map_apply e.symm.measurable hme]
  change sample {w | ∀ i : Fin n, proc (t i.succ) (e (e.symm w)) ∈ A i} = _
  simpa only [MeasurableEquiv.apply_symm_apply] using hr n t ht hmono htf A hA

end OMA.S_mo_112102

open OMA.S_mo_112102

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_112102.main) := by
  intro h
  obtain ⟨ν, hν⟩ := h 1 0 zero_lt_one dens
  let e := MeasurableEquiv.ulift (α := Sample)
  let μ := Measure.map e.symm sample
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map e.symm.measurable.aemeasurable
  obtain ⟨hac, hm⟩ := hν _ μ _ (proc_realizes_lift e)
  have eq : (fun ω => ∫ t in (0 : ℝ)..1, proc t (e ω)) = fun _ => (1/2 : ℝ) :=
    funext fun ω => proc_integral (e ω)
  rw [eq, Measure.map_const, measure_univ, one_smul] at hm
  have hz := hac (show volume ({(1/2 : ℝ)} : Set ℝ) = 0 from Real.volume_singleton)
  rw [← hm] at hz
  simp at hz
