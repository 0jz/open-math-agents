import OMAStatements.S_mo_180190

namespace OMA
open MeasureTheory Metric Set
open scoped ENNReal NNReal

lemma separatedVolume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {s : Set E} [Fintype s] {r : ℝ}
    (hr : 0 < r) (hs : s ⊆ closedBall 0 1)
    (hd : ∀ x y : s, x ≠ y → 2 * r < dist x.1 y.1) :
    (Fintype.card s : ℝ≥0∞) * ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (ball 0 1) ≤
      ENNReal.ofReal ((1 + r) ^ Module.finrank ℝ E) * μ (ball 0 1) := by
  have hm : Pairwise (Function.onFun Disjoint (fun x : s => ball x.1 r)) := by
    intro x y hxy
    refine Set.disjoint_left.mpr ?_
    intro z hx hy
    have hx' := mem_ball.mp hx
    have hy' := mem_ball.mp hy
    have ht := dist_triangle_left x.1 y.1 z
    linarith [hd x y hxy]
  have hu : (⋃ x : s, ball x.1 r) ⊆ ball (0 : E) (1 + r) := by
    intro z hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz
    have hx' := mem_ball.mp hx
    have h0 := mem_closedBall.mp (hs x.2)
    exact mem_ball.mpr (by linarith [dist_triangle z x.1 (0 : E)])
  have h := measure_mono (μ := μ) hu
  rw [measure_iUnion hm (fun _ => measurableSet_ball), tsum_fintype,
      μ.addHaar_ball_of_pos 0 (by positivity : 0 < 1 + r)] at h
  simpa only [μ.addHaar_ball_of_pos _ hr, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_assoc] using h

lemma coverVolume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] (s : ι → E) {r : ℝ}
    (hr : 0 ≤ r) (hs : closedBall (0 : E) 1 ⊆ ⋃ x, closedBall (s x) r) :
    μ (closedBall 0 1) ≤ (Fintype.card ι : ℝ≥0∞) *
      ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (closedBall 0 1) := by
  have h := (measure_mono (μ := μ) hs).trans (measure_iUnion_le (fun x => closedBall (s x) r))
  rw [tsum_fintype] at h
  simpa only [μ.addHaar_closedBall' _ hr, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_assoc] using h

lemma imageUpper {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MetricSpace F] (f : E → F) (hf : LipschitzWith 1 f)
    (ε : ℝ) (hε : 0 < ε) :
    (coveringNumber ε.toNNReal (f '' closedBall 0 1)).toENNReal ≤
      ENNReal.ofReal ((1 + 2 / ε) ^ Module.finrank ℝ E) := by
  classical
  let B : Set E := closedBall 0 1
  let e := ε.toNNReal
  have he : (e : ℝ) = ε := Real.coe_toNNReal _ hε.le
  have he' : 0 < e := by exact_mod_cast (he.symm ▸ hε)
  obtain ⟨C, -, hCf, hC⟩ := exists_finite_isCover_of_isCompact
    (ε := e / 2) (by positivity : e / 2 ≠ 0) (isCompact_closedBall (0 : E) 1)
  have hp := (packingNumber_two_mul_le_externalCoveringNumber (e / 2) B).trans
    hC.externalCoveringNumber_le_encard
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0)] at hp
  have hp' : packingNumber e B ≠ ⊤ := ne_of_lt (hp.trans_lt hCf.encard_lt_top)
  let s := maximalSeparatedSet e B
  have hs : s ⊆ B := maximalSeparatedSet_subset
  have hsf : s.Finite := by
    apply Set.encard_ne_top_iff.mp
    exact (encard_maximalSeparatedSet hp').trans_ne hp'
  letI := hsf.fintype
  have hc : IsCover e (f '' B) (f '' s) := by
    simpa only [one_mul] using (isCover_maximalSeparatedSet hp').image_lipschitz hf
  have hcov := (hc.coveringNumber_le_encard (image_mono hs)).trans (Set.encard_image_le f s)
  apply (ENat.toENNReal_mono hcov).trans
  rw [← Set.coe_fintypeCard s, ENat.toENNReal_coe]
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let μ := (Module.finBasis ℝ E).addHaar
  have hpos : μ (ball 0 1) ≠ 0 := by
    exact ne_of_gt (IsOpen.measure_pos μ isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩)
  have hfin : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h := separatedVolume μ (r := ε / 2) (by positivity) hs (fun x y hxy => by
    have hd := isSeparated_maximalSeparatedSet (ε := e) (A := B) x.2 y.2
      (fun h => hxy (Subtype.ext h))
    change (e : ℝ≥0∞) < edist x.1 y.1 at hd
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, he] at hd
    have : ε < dist x.1 y.1 := lt_of_not_ge fun hn => hd.not_ge (ENNReal.ofReal_le_ofReal hn)
    linarith)
  have hh := (ENNReal.mul_le_mul_iff_left hpos hfin).mp h
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hh
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  have halg : (1 + ε / 2) / (ε / 2) = 1 + 2 / ε := by field_simp <;> ring
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  rw [← halg, div_pow, le_div_iff₀ (by positivity)]
  exact hreal

lemma imageLower {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MetricSpace F] (f : E → F) {K : ℝ≥0} (hK : 0 < K)
    (hf : AntilipschitzWith K f) (ε : ℝ) (hε : 0 < ε) :
    ENNReal.ofReal ((1 / ((K : ℝ) * ε)) ^ Module.finrank ℝ E) ≤
      (coveringNumber ε.toNNReal (f '' closedBall 0 1)).toENNReal := by
  classical
  let B : Set E := closedBall 0 1
  let e := ε.toNNReal
  by_cases htop : coveringNumber e (f '' B) = ⊤
  · change _ ≤ (coveringNumber e (f '' B)).toENNReal
    simp [htop]
  obtain ⟨C, hCs, hCf, hC, hCard⟩ := exists_set_encard_eq_coveringNumber htop
  letI := hCf.fintype
  have hchoose (x : C) : ∃ y ∈ B, f y = x.1 := hCs x.2
  choose g hg hg' using hchoose
  have hu : B ⊆ ⋃ x : C, closedBall (g x) ((K : ℝ) * ε) := by
    intro z hz
    obtain ⟨v, hv, hd⟩ := hC (show f z ∈ f '' B from ⟨z, hz, rfl⟩)
    refine Set.mem_iUnion.mpr ⟨⟨v,hv⟩, mem_closedBall.mpr ?_⟩
    have hz' := hf.le_mul_dist z (g ⟨v,hv⟩)
    rw [hg'] at hz'
    apply hz'.trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    change edist (f z) v ≤ (e : ℝ≥0∞) at hd
    simpa only [e, edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hε.le,
      ENNReal.ofReal_le_ofReal_iff hε.le] using hd
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let μ := (Module.finBasis ℝ E).addHaar
  have hpos : μ (closedBall 0 1) ≠ 0 := by
    exact ne_of_gt ((IsOpen.measure_pos μ isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩).trans_le
      (measure_mono ball_subset_closedBall))
  have hfin : μ (closedBall 0 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have h := coverVolume μ g (by positivity) hu
  have hh : (1 : ℝ≥0∞) ≤ (Fintype.card C : ℝ≥0∞) *
      ENNReal.ofReal (((K : ℝ) * ε) ^ Module.finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left hpos hfin).mp (by simpa only [one_mul] using h)
  change _ ≤ (coveringNumber e (f '' B)).toENNReal
  rw [← hCard, ← Set.coe_fintypeCard C, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one] at hh
  apply ENNReal.ofReal_le_ofReal
  rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
  simpa only [mul_comm] using (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

open S_mo_180190

noncomputable def rankMap {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun p := Matrix.vecMulVec a p.1 + Matrix.vecMulVec p.2 b
  map_add' p q := by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_add, add_mul]
    ring
  map_smul' c p := by
    ext i j
    simp [Matrix.vecMulVec_apply]
    ring

lemma rankMap_dim {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    Module.finrank ℝ (LinearMap.range (rankMap a b)) = m + n - 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra! h
    exact hb (funext h)
  have hk : LinearMap.ker (rankMap a b) = Submodule.span ℝ {(b, -a)} := by
    ext p
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hp
      have hh (u : Fin m) (v : Fin n) : a u * p.1 v + p.2 u * b v = 0 := by
        simpa [rankMap, Matrix.vecMulVec_apply] using congrArg (fun M : Matrix (Fin m) (Fin n) ℝ => M u v) hp
      refine ⟨-(p.2 i) / a i, Prod.ext (funext fun v => ?_) (funext fun u => ?_)⟩
      · change (-(p.2 i) / a i) * b v = p.1 v
        field_simp
        linarith [hh i v]
      · change (-(p.2 i) / a i) * -a u = p.2 u
        field_simp
        apply (mul_left_inj' hj).mp
        linear_combination a u * hh i j - a i * hh u j
    · rintro ⟨c, rfl⟩
      ext u v
      simp [rankMap, Matrix.vecMulVec_apply]
  have hv : (b, -a) ≠ 0 := fun h => hb (congrArg Prod.fst h)
  have h := (rankMap a b).finrank_range_add_finrank_ker
  rw [hk, finrank_span_singleton hv, Module.finrank_prod] at h
  simp at h
  omega

open scoped Matrix.Norms.Frobenius in
noncomputable def froNorm {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : ℝ := ‖X‖

lemma froNorm_eq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    froNorm X = Real.sqrt (∑ i, ∑ j, ‖X i j‖ ^ 2) := by
  rw [froNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

section
open scoped Matrix.Norms.L2Operator

noncomputable def fourierMap (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℂ where
  toFun X := Matrix.hadamard (dftRows m n) (X.map Complex.ofReal)
  map_add' X Y := by
    ext i j
    simp [Matrix.hadamard_apply, mul_add]
  map_smul' c X := by
    ext i j
    simp [Matrix.hadamard_apply, Complex.real_smul]
    ring

lemma dftNorm {m n : ℕ} (i : Fin m) (j : Fin n) : ‖dftRows m n i j‖ = 1 := by
  simp only [dftRows, Matrix.of_apply, ZMod.stdAddChar_apply, Circle.norm_coe]

lemma fourierMap_inj (m n : ℕ) : Function.Injective (fourierMap m n) := by
  intro X Y h
  ext i j
  have h₁ := congrArg (fun M : Matrix (Fin m) (Fin n) ℂ => M i j) h
  change dftRows m n i j * (X i j : ℂ) = dftRows m n i j * (Y i j : ℂ) at h₁
  have hz : dftRows m n i j ≠ 0 := by
    intro hh
    simpa [hh] using dftNorm i j
  exact Complex.ofReal_injective ((mul_right_inj' hz).mp h₁)

lemma op_le_sum {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ‖X‖ ≤ Real.sqrt (∑ i, ∑ j, ‖X i j‖ ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  have hx : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) X x : EuclideanSpace ℂ (Fin m)) =
      WithLp.toLp 2 (X.mulVec x.ofLp) := rfl
  rw [hx]
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  simp only [← pow_two]
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq x,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  change ‖∑ j, X i j * x.ofLp j‖ ^ 2 ≤ _
  calc
    _ ≤ (∑ j, ‖X i j‖ * ‖x.ofLp j‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ _
      simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset (Fin n)) (fun j => X i j * x.ofLp j)
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma fourierMap_bound {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖fourierMap m n X‖ ≤ froNorm X := by
  refine (op_le_sum _).trans_eq ?_
  rw [froNorm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change ‖dftRows m n i j * (X i j : ℂ)‖ ^ 2 = _
  rw [norm_mul, dftNorm, one_mul, Complex.norm_real]

end
end OMA

open OMA OMA.S_mo_180190
open scoped ENNReal NNReal

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_180190.main := by
  intro m n _ a b ha hb
  dsimp only
  letI : NormedAddCommGroup (Matrix (Fin m) (Fin n) ℝ) := Matrix.frobeniusNormedAddCommGroup
  letI : NormedSpace ℝ (Matrix (Fin m) (Fin n) ℝ) := Matrix.frobeniusNormedSpace
  letI : NormedAddCommGroup (Matrix (Fin m) (Fin n) ℂ) := Matrix.instL2OpNormedAddCommGroup
  letI : NormedSpace ℂ (Matrix (Fin m) (Fin n) ℂ) := Matrix.instL2OpNormedSpace
  letI : NormedSpace ℝ (Matrix (Fin m) (Fin n) ℂ) := NormedSpace.restrictScalars ℝ ℂ _
  let E := LinearMap.range (rankMap a.ofLp b.ofLp)
  let f : E →ₗ[ℝ] Matrix (Fin m) (Fin n) ℂ := (fourierMap m n).comp E.subtype
  have hf : Function.Injective f := (fourierMap_inj m n).comp Subtype.val_injective
  have hf₁ : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact fourierMap_bound (x - y).val
  have hS : f '' Metric.closedBall (0 : E) 1 = matrixSet a b := by
    ext A
    constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨⟨x, y⟩, h⟩ := X.property
      refine ⟨x, y, ?_, ?_⟩
      · have hh := mem_closedBall_zero_iff.mp hX
        change froNorm X.val ≤ 1 at hh
        rw [← h] at hh
        exact hh
      · change fourierMap m n X.val = fourierMap m n (rankMap a.ofLp b.ofLp (x,y))
        rw [h]
    · rintro ⟨x, y, h, rfl⟩
      refine ⟨⟨rankMap a.ofLp b.ofLp (x,y), ⟨(x,y), rfl⟩⟩, ?_, rfl⟩
      exact mem_closedBall_zero_iff.mpr h
  have ha' : a.ofLp ≠ 0 := by
    intro h
    have : a = 0 := WithLp.ofLp_injective 2 h
    simp [this] at ha
  have hb' : b.ofLp ≠ 0 := by
    intro h
    have : b = 0 := WithLp.ofLp_injective 2 h
    simp [this] at hb
  have hd : Module.finrank ℝ E = m + n - 1 := rankMap_dim _ _ ha' hb'
  obtain ⟨K, hK, hf₂⟩ := f.injective_iff_antilipschitz.mp hf
  rw [← hS, ← hd]
  refine ⟨imageUpper f hf₁, (1 / (3 * (K : ℝ))) ^ Module.finrank ℝ E, 1,
    by positivity, zero_lt_one, ?_⟩
  intro ε hε hε₁
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (imageLower f hK hf₂ ε hε)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  have h1 : (1 + 2 / ε) ≤ 3 / ε := by
    apply (le_div_iff₀ hε).2
    have heq : (1 + 2 / ε) * ε = ε + 2 := by field_simp
    rw [heq]
    linarith
  calc
    _ ≤ (1 / (3 * (K : ℝ))) * (3 / ε) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by field_simp
