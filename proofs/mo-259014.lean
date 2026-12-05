import OMAStatements.S_mo_259014

open OMA.S_mo_259014 MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal

namespace OMA
abbrev E := Rn 2

def coord (i : Fin 2) (x : E) : ℝ := x.ofLp i

def den (x : E) : ℝ := 1 + coord 0 x ^ 2 + coord 1 x ^ 2

def num (x : E) : ℝ := coord 0 x * coord 1 x

noncomputable def counter (x : E) : ℝ := num x / den x

lemma coord_smooth (i : Fin 2) : ContDiff ℝ ∞ (coord i) :=
  (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff

lemma den_pos (x : E) : 0 < den x := by
  unfold den
  positivity

lemma den_smooth : ContDiff ℝ ∞ den := by
  have h0 := coord_smooth 0
  have h1 := coord_smooth 1
  unfold den
  fun_prop

lemma num_smooth : ContDiff ℝ ∞ num := (coord_smooth 0).mul (coord_smooth 1)

lemma counter_smooth : ContDiff ℝ ∞ counter :=
  num_smooth.div den_smooth (fun x => (den_pos x).ne')

lemma counter_bound (x : E) : |counter x| ≤ 1 := by
  rw [counter, abs_div, abs_of_pos (den_pos x), div_le_iff₀ (den_pos x), one_mul, abs_le]
  unfold den num
  constructor <;> nlinarith [sq_nonneg (coord 0 x - coord 1 x), sq_nonneg (coord 0 x + coord 1 x)]

lemma cd_eq {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) (x : E) :
    coordDeriv i f x = fderiv ℝ f x (EuclideanSpace.basisFun (Fin 2) ℝ i) :=
  (hf.differentiable (by simp) x).lineDeriv_eq_fderiv

lemma cd_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (coordDeriv i f) := by
  change ContDiff ℝ ∞ (fun x => coordDeriv i f x)
  simp_rw [cd_eq hf]
  have hh : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact hh.clm_apply contDiff_const

lemma cd_support {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (i : Fin 2) :
    HasCompactSupport (coordDeriv i f) := by
  change HasCompactSupport (fun x => coordDeriv i f x)
  simp_rw [cd_eq hf]
  exact hs.fderiv_apply ℝ _

lemma byparts {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) (i : Fin 2) :
    (∫ x, f x * coordDeriv i g x) = -(∫ x, coordDeriv i f x * g x) := by
  have hint (a b : E → ℝ) (ha : Continuous a) (hb : Continuous b) (hbc : HasCompactSupport b) :
      Integrable (fun x => a x * b x) := (ha.mul hb).integrable_of_hasCompactSupport hbc.mul_left
  simp_rw [cd_eq hf, cd_eq hg]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · simpa only [← cd_eq hf] using hint _ _ (cd_smooth hf i).continuous hg.continuous hs
  · simpa only [← cd_eq hg] using hint _ _ hf.continuous (cd_smooth hg i).continuous (cd_support hg hs i)
  · exact hint _ _ hf.continuous hg.continuous hs
  · exact fun x _ => hf.differentiable (by simp) x
  · exact fun x _ => hg.differentiable (by simp) x

lemma counter_weak : IsWeakHessian counter (classicalHessian counter) := by
  intro i j φ hφ hs
  change (∫ x, coordDeriv i (coordDeriv j counter) x * φ x) =
    (∫ x, counter x * coordDeriv j (coordDeriv i φ) x)
  rw [byparts counter_smooth (cd_smooth hφ i) (cd_support hφ hs i) j,
    byparts (cd_smooth counter_smooth j) hφ hs i, neg_neg]

lemma cd_add {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 2) (x : E) :
    coordDeriv i (fun y => f y + g y) x = coordDeriv i f x + coordDeriv i g x := by
  rw [cd_eq (hf.add hg), cd_eq hf, cd_eq hg]
  change (fderiv ℝ (f + g) x) _ = _
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

lemma cd_mul {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 2) (x : E) :
    coordDeriv i (fun y => f y * g y) x = coordDeriv i f x * g x + f x * coordDeriv i g x := by
  rw [cd_eq (hf.mul hg), cd_eq hf, cd_eq hg]
  change (fderiv ℝ (f * g) x) _ = _
  rw [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp [mul_comm, add_comm]

@[simp] lemma cd_const (i : Fin 2) (c : ℝ) (x : E) : coordDeriv i (fun _ => c) x = 0 := by
  rw [cd_eq contDiff_const]
  simp

lemma cd_coord (i j : Fin 2) (x : E) : coordDeriv i (coord j) x = if i = j then 1 else 0 := by
  rw [cd_eq (coord_smooth j)]
  change fderiv ℝ (EuclideanSpace.proj j : E →L[ℝ] ℝ) x _ = _
  rw [ContinuousLinearMap.fderiv]
  change (EuclideanSpace.basisFun (Fin 2) ℝ i).ofLp j = _
  simp [EuclideanSpace.basisFun_apply, eq_comm]

lemma coord_norm (i : Fin 2) (x : E) : |coord i x| ≤ ‖x‖ := PiLp.norm_apply_le x i

lemma den_norm (x : E) : den x = 1 + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [den, coord, add_assoc]

lemma cd_den (i : Fin 2) : coordDeriv i den = fun x => 2 * coord i x := by
  funext x
  change coordDeriv i (fun y => 1 + coord 0 y ^ 2 + coord 1 y ^ 2) x = _
  simp only [pow_two]
  rw [cd_add (by have hh := coord_smooth 0; fun_prop) ((coord_smooth 1).mul (coord_smooth 1)),
    cd_add contDiff_const ((coord_smooth 0).mul (coord_smooth 0)),
    cd_mul (coord_smooth 0) (coord_smooth 0), cd_mul (coord_smooth 1) (coord_smooth 1)]
  fin_cases i <;> norm_num [cd_coord] <;> ring

lemma cd_num (i : Fin 2) : coordDeriv i num = coord (1 - i) := by
  funext x
  unfold num
  rw [cd_mul (coord_smooth 0) (coord_smooth 1)]
  fin_cases i <;> norm_num [cd_coord]

lemma first_id (i : Fin 2) : (fun x => coordDeriv i counter x * den x + counter x * coordDeriv i den x) = coordDeriv i num := by
  have he : (fun x => counter x * den x) = num := by
    funext x
    exact div_mul_cancel₀ _ (den_pos x).ne'
  funext x
  rw [← cd_mul counter_smooth den_smooth, he]

lemma den_first_bound (i : Fin 2) (x : E) : |coordDeriv i den x| ≤ 2 * ‖x‖ := by
  rw [cd_den, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  exact mul_le_mul_of_nonneg_left (coord_norm i x) (by norm_num)

lemma first_bound (i : Fin 2) (x : E) : |coordDeriv i counter x| * ‖x‖ ≤ 3 := by
  have he := congrFun (first_id i) x
  have h₁ : |coordDeriv i counter x| * den x ≤ 3 * ‖x‖ := calc
    _ = |coordDeriv i num x - counter x * coordDeriv i den x| := by
      rw [show coordDeriv i num x - counter x * coordDeriv i den x = coordDeriv i counter x * den x by linarith, abs_mul, abs_of_pos (den_pos x)]
    _ ≤ |coordDeriv i num x| + |counter x * coordDeriv i den x| := abs_sub _ _
    _ ≤ 3 * ‖x‖ := by
      rw [cd_num, abs_mul]
      have hh := mul_le_mul (counter_bound x) (den_first_bound i x) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      linarith [coord_norm (1-i) x]
  apply (le_of_mul_le_mul_right _ (den_pos x))
  calc
    _ = (|coordDeriv i counter x| * den x) * ‖x‖ := by ring
    _ ≤ (3 * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
    _ ≤ 3 * den x := by rw [den_norm]; nlinarith

lemma second_bound (i j : Fin 2) (x : E) : |coordDeriv i (coordDeriv j counter) x| ≤ 15 / den x := by
  apply (le_div_iff₀ (den_pos x)).2
  have he := congrArg (fun f : E → ℝ => coordDeriv i f x) (first_id j)
  change coordDeriv i (fun y => coordDeriv j counter y * den y + counter y * coordDeriv j den y) x = _ at he
  rw [cd_add ((cd_smooth counter_smooth j).mul den_smooth)
    (counter_smooth.mul (cd_smooth den_smooth j)), cd_mul (cd_smooth counter_smooth j) den_smooth,
    cd_mul counter_smooth (cd_smooth den_smooth j)] at he
  have hn : |coordDeriv i (coordDeriv j num) x| ≤ 1 := by
    rw [cd_num, cd_coord]
    split <;> norm_num
  have hd : |coordDeriv i (coordDeriv j den) x| ≤ 2 := by
    rw [cd_den, cd_mul contDiff_const (coord_smooth j), cd_const, cd_coord]
    split <;> norm_num
  have hcross (k l : Fin 2) : |coordDeriv k counter x * coordDeriv l den x| ≤ 6 := by
    rw [abs_mul]
    calc
      _ ≤ |coordDeriv k counter x| * (2 * ‖x‖) := mul_le_mul_of_nonneg_left (den_first_bound l x) (abs_nonneg _)
      _ ≤ 6 := by linarith [first_bound k x]
  have hlast : |counter x * coordDeriv i (coordDeriv j den) x| ≤ 2 := by
    rw [abs_mul]
    simpa using mul_le_mul (counter_bound x) hd (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  rw [← abs_of_pos (den_pos x), ← abs_mul, show coordDeriv i (coordDeriv j counter) x * den x =
    coordDeriv i (coordDeriv j num) x - coordDeriv j counter x * coordDeriv i den x -
    coordDeriv i counter x * coordDeriv j den x - counter x * coordDeriv i (coordDeriv j den) x by linarith]
  linarith [abs_sub (coordDeriv i (coordDeriv j num) x) (coordDeriv j counter x * coordDeriv i den x),
    abs_sub (coordDeriv i (coordDeriv j num) x - coordDeriv j counter x * coordDeriv i den x) (coordDeriv i counter x * coordDeriv j den x),
    abs_sub (coordDeriv i (coordDeriv j num) x - coordDeriv j counter x * coordDeriv i den x - coordDeriv i counter x * coordDeriv j den x) (counter x * coordDeriv i (coordDeriv j den) x), hcross j i, hcross i j]

lemma hess_cont : Continuous (classicalHessian counter) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi (fun ij => (cd_smooth (cd_smooth counter_smooth ij.2) ij.1).continuous)

lemma counter_mem : MemLp (classicalHessian counter) (ENNReal.ofReal (2 : ℝ)) volume := by
  rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
  apply (memLp_two_iff_integrable_sq_norm hess_cont.aestronglyMeasurable).2
  have hi : Integrable (fun x : E => (den x ^ 2)⁻¹) := by
    have hh := integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume) (r := 4)
      (by norm_num [E, Rn, EuclideanSpace])
    convert hh using 1
    ext x
    rw [← den_norm, show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num, Real.rpow_neg (den_pos x).le, Real.rpow_two]
  apply (hi.const_mul 900).mono' (hess_cont.norm.pow 2).aestronglyMeasurable
  filter_upwards with x
  change ‖(‖classicalHessian counter x‖ ^ 2 : ℝ)‖ ≤ 900 * (den x ^ 2)⁻¹
  rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ij : Fin 2 × Fin 2, (15 / den x) ^ 2 := by
      apply Finset.sum_le_sum
      intro ij _
      exact pow_le_pow_left₀ (abs_nonneg _) (second_bound ij.1 ij.2 x) 2
    _ = _ := by simp [div_pow, div_eq_mul_inv]; ring

def rect (a b c d : ℝ) : Set E := {x | coord 0 x ∈ Ioo a b ∧ coord 1 x ∈ Ioo c d}

lemma rect_repr (a b c d : ℝ) : rect a b c d =
    WithLp.ofLp ⁻¹' (univ.pi (fun i : Fin 2 => Ioo (if i = 0 then a else c) (if i = 0 then b else d))) := by
  ext x
  simp only [rect, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, true_implies, Fin.forall_fin_two]
  norm_num [coord]

lemma rect_meas (a b c d : ℝ) : MeasurableSet (rect a b c d) := by
  exact ((coord_smooth 0).continuous.measurable measurableSet_Ioo).inter
    ((coord_smooth 1).continuous.measurable measurableSet_Ioo)

lemma rect_vol (a b c d : ℝ) : volume (rect a b c d) = ENNReal.ofReal (b-a) * ENNReal.ofReal (d-c) := by
  rw [rect_repr, (PiLp.volume_preserving_ofLp (ι := Fin 2)).measure_preimage (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)).nullMeasurableSet,
    Real.volume_pi_Ioo, Fin.prod_univ_two]
  norm_num

lemma rect_fin (a b c d : ℝ) : volume (rect a b c d) ≠ ⊤ := by
  rw [rect_vol]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma rect_real (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (rect a b c d) = (b-a)*(d-c) := by
  rw [Measure.real, rect_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

lemma cube_rect (a : E) (r : ℝ) :
    {x : E | ∀ i : Fin 2, |x.ofLp i - a.ofLp i| < r} =
    rect (coord 0 a - r) (coord 0 a + r) (coord 1 a - r) (coord 1 a + r) := by
  ext x
  simp only [mem_ofPred_eq, Fin.forall_fin_two, rect, mem_Ioo, abs_lt, coord]
  constructor <;> intro h <;> rcases h with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma av_bdd {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x, |f x| ≤ C) : |average μ f| ≤ C := by
  have hh := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using h x))
  rw [average_eq, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity), ← div_eq_inv_mul]
  by_cases hz : μ.real univ = 0
  · simp [hz, hC]
  · exact (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).2 (by simpa [Real.norm_eq_abs] using hh)

lemma counter_bmo : bmoSeminorm counter < ⊤ := by
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := 2))
  unfold bmoSeminorm
  refine iSup_le (fun a => iSup_le (fun r => ?_))
  dsimp only
  rw [cube_rect]
  let Q := rect (coord 0 a - r.val) (coord 0 a + r.val) (coord 1 a - r.val) (coord 1 a + r.val)
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact (rect_fin _ _ _ _).lt_top⟩
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (le_abs_self _)
  apply av_bdd (by norm_num)
  intro x
  rw [abs_abs]
  have h := av_bdd (μ := volume.restrict Q) (by norm_num) counter_bound
  linarith [abs_sub (counter x) (average (volume.restrict Q) counter), counter_bound x]

lemma lower_on_rect {a b c d : ℝ} {f : E → ℝ} (hf : Continuous f) :
    IntegrableOn f (rect a b c d) := by
  let K := {x : E | coord 0 x ∈ Icc a b ∧ coord 1 x ∈ Icc c d}
  have hk : IsCompact K := by
    have hc0 := (coord_smooth 0).continuous
    have hc1 := (coord_smooth 1).continuous
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_Icc.preimage hc0).inter (isClosed_Icc.preimage hc1)
    · apply (isCompact_closedBall (0 : E) (|a|+|b|+|c|+|d|)).isBounded.subset
      intro x hx
      change coord 0 x ∈ Icc a b ∧ coord 1 x ∈ Icc c d at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hh : ‖x‖ ≤ |coord 0 x| + |coord 1 x| := by
        have hsq : ‖x‖ ^ 2 = coord 0 x ^ 2 + coord 1 x ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [coord]
        by_contra! hh
        have hlt := pow_lt_pow_left₀ hh (by positivity) (by norm_num : 2 ≠ 0)
        nlinarith [mul_nonneg (abs_nonneg (coord 0 x)) (abs_nonneg (coord 1 x)),
          sq_abs (coord 0 x), sq_abs (coord 1 x)]
      have h0 : |coord 0 x| ≤ |a| + |b| := by
        rw [abs_le]; constructor <;> linarith [hx.1.1,hx.1.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
      have h1 : |coord 1 x| ≤ |c| + |d| := by
        rw [abs_le]; constructor <;> linarith [hx.2.1,hx.2.2, neg_abs_le c, le_abs_self d, abs_nonneg c, abs_nonneg d]
      linarith
  exact (hf.continuousOn.integrableOn_compact hk).mono_set (fun x hx =>
    ⟨⟨hx.1.1.le,hx.1.2.le⟩,⟨hx.2.1.le,hx.2.2.le⟩⟩)

lemma rect_counter_pos {R : ℝ} (hR : 1 ≤ R) {x : E} (hx : x ∈ rect (R/2) R R (3*R)) :
    (1/22 : ℝ) ≤ counter x := by
  rcases hx with ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
  unfold counter num den
  apply (le_div_iff₀ (den_pos x)).2
  change 1 / 22 * (1 + coord 0 x ^ 2 + coord 1 x ^ 2) ≤ coord 0 x * coord 1 x
  have a : 0 ≤ coord 0 x := by linarith
  have c : 0 ≤ coord 1 x := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hc.le),
    mul_nonneg (sub_nonneg.mpr ha.le) (show 0 ≤ R by linarith),
    mul_nonneg (sub_nonneg.mpr hc.le) (show 0 ≤ R by linarith),
    mul_nonneg (sub_nonneg.mpr hb.le) (show 0 ≤ R + coord 0 x by linarith),
    mul_nonneg (sub_nonneg.mpr hd.le) (show 0 ≤ 3 * R + coord 1 x by linarith),
    mul_nonneg (show 0 ≤ R - 1 by linarith) (show 0 ≤ R + 1 by linarith)]

lemma rect_counter_neg {R : ℝ} (hR : 1 ≤ R) {x : E} (hx : x ∈ rect (-R) (-(R/2)) R (3*R)) :
    counter x ≤ -(1/22 : ℝ) := by
  let y : E := WithLp.toLp 2 (fun i => if i = 0 then -coord 0 x else coord 1 x)
  have hy0 : coord 0 y = -coord 0 x := by simp [y, coord]
  have hy1 : coord 1 y = coord 1 x := by norm_num [y, coord]
  have hy : y ∈ rect (R/2) R R (3*R) := by
    rcases hx with ⟨⟨ha,hb⟩,hc⟩
    exact ⟨⟨by rw [hy0]; linarith, by rw [hy0]; linarith⟩, by simpa only [mem_Ioo, hy1] using hc⟩
  have hp := rect_counter_pos hR hy
  rw [show counter y = -counter x by simp [counter, den, num, hy0, hy1, neg_div]] at hp
  linarith

lemma counter_far (v : E → ℝ) (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v) :
    ENNReal.ofReal (1/100 : ℝ) ≤ bmoSeminorm (fun x => counter x - v x) := by
  obtain ⟨s, hs'⟩ := hs.isBounded.subset_closedBall (0 : E)
  let R := max 1 s
  have hR : 1 ≤ R := le_max_left _ _
  let a : E := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 0 else 2*R)
  let r : {r : ℝ // 0 < r} := ⟨R, by linarith⟩
  let Q := rect (-R) R R (3*R)
  have hQ : {x : E | ∀ i : Fin 2, |x.ofLp i - a.ofLp i| < r.val} = Q := by
    rw [cube_rect]
    have h0 : coord 0 a = 0 := by simp [a, coord]
    have h1 : coord 1 a = 2*R := by norm_num [a, coord]
    change rect (coord 0 a - R) (coord 0 a + R) (coord 1 a - R) (coord 1 a + R) = Q
    rw [h0, h1, zero_sub, zero_add, show 2*R-R=R by ring, show 2*R+R=3*R by ring]
  have hz : ∀ x ∈ Q, v x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hx'
    have hb := hs' hx'
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    have he := hx.2.1
    have h := coord_norm 1 x
    change R < coord 1 x at he
    exact (not_lt_of_ge (le_trans (le_trans (le_trans (le_abs_self _) h) hb) (le_max_right 1 s))) he
  let f := fun x => counter x - v x
  let m := average (volume.restrict Q) f
  let g := fun x => |f x - m|
  have gi : IntegrableOn g Q := lower_on_rect ((counter_smooth.continuous.sub hv.continuous).sub continuous_const).abs
  have hsub (a b : ℝ) (hl : -R ≤ a) (hu : b ≤ R) (hw : b-a=R/2)
      (hg : ∀ x ∈ rect a b R (3*R), (1/22 : ℝ) ≤ g x) : R^2 / 22 ≤ ∫ x in Q, g x := by
    let S := rect a b R (3*R)
    have ss : S ⊆ Q := fun x hx => ⟨⟨hl.trans_lt hx.1.1,hx.1.2.trans_le hu⟩,hx.2⟩
    have hh := setIntegral_ge_of_const_le_real (rect_meas a b R (3*R)) (rect_fin a b R (3*R)) hg (gi.mono_set ss)
    rw [rect_real _ _ _ _ (by linarith) (by linarith), hw] at hh
    have hm := setIntegral_mono_set gi (Eventually.of_forall (fun x => abs_nonneg (f x-m))) (Eventually.of_forall ss)
    calc
      _ = (1/22 : ℝ) * (R/2 * (3*R-R)) := by ring
      _ ≤ ∫ x in S, g x := hh
      _ ≤ _ := hm
  have hg : R^2 / 22 ≤ ∫ x in Q, g x := by
    by_cases hm : m ≤ 0
    · apply hsub (R/2) R (by linarith) le_rfl (by ring)
      intro x hx
      have hxQ : x ∈ Q := ⟨⟨by linarith [hx.1.1],hx.1.2⟩, hx.2⟩
      have hh := rect_counter_pos hR hx
      change (1/22 : ℝ) ≤ |counter x - v x - m|
      rw [hz x hxQ, sub_zero]
      linarith [le_abs_self (counter x-m)]
    · apply hsub (-R) (-(R/2)) le_rfl (by linarith) (by ring)
      intro x hx
      have hxQ : x ∈ Q := ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, hx.2⟩
      have hh := rect_counter_neg hR hx
      change (1/22 : ℝ) ≤ |counter x - v x - m|
      rw [hz x hxQ, sub_zero]
      linarith [neg_abs_le (counter x-m)]
  unfold bmoSeminorm
  refine le_trans ?_ (le_iSup_of_le a (le_iSup_of_le r le_rfl))
  rw [hQ]
  apply ENNReal.ofReal_le_ofReal
  change (1/100 : ℝ) ≤ average (volume.restrict Q) g
  rw [average_eq, smul_eq_mul, ← div_eq_inv_mul, Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    ← Measure.real, rect_real _ _ _ _ (by linarith) (by linarith)]
  apply (le_div_iff₀ (mul_pos (by linarith) (by linarith))).2
  nlinarith [sq_nonneg R]

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259014.main) := by
  intro h
  obtain ⟨v, hv, hb, _⟩ := h 2 (by norm_num) 2 (by norm_num) OMA.counter
    (classicalHessian OMA.counter) OMA.counter_smooth.continuous.locallyIntegrable
    OMA.counter_bmo OMA.counter_mem OMA.counter_weak
  have hh := (tendsto_order.1 hb).2 (ENNReal.ofReal (1/100 : ℝ)) (by positivity)
  obtain ⟨n, hn⟩ := hh.exists
  exact (not_lt_of_ge (OMA.counter_far (v n) (hv n).1 (hv n).2)) hn