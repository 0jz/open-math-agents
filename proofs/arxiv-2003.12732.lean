import OMAStatements.S_arxiv_2003_12732

/-!
# Disproof of `arxiv-2003.12732` (Continuous-time realizability of uniform quantum walks)

Disproves `OMA.S_arxiv_2003_12732.main` (`Realizable`) on `d = 1` and `H = ℓ²(ℤ, ℂ)` with
position-dual representation `(q(k) f)_n = exp(i k₀ n) f_n` and right shift `(u f)_n = f_{n - 1}`:
- `q` is strongly continuous and `q(k) u q(-k) = exp(i k₀) • u`, so `u` is uniform.
- Any uniform continuous-time realization `v` gives a uniform unitary square root `w = v(1/2)`
  satisfying `w^2 = u`.
- Since `w` and every conjugate `W(t) = q(t) w q(-t)` commute with the bilateral shift `u`,
  they are shift-invariant bounded linear operators on `ℓ²(ℤ)` and hence pairwise commute.
- Setting `S(t) = exp(-i t / 2) • (W(t) ∘ w⁻¹)` defines an operator-norm continuous path of
  pairwise commuting involutions (`S(t)² = id`, `‖S(t)‖ ≤ 1`). Whenever `‖S(t₁) - S(t₂)‖ < 2`,
  the idempotent `P = (1/2) • (id - S(t₁) ∘ S(t₂))` has `‖P‖ < 1`, forcing `P = 0` and
  `S(t₁) = S(t₂)`.
- Thus `S` is locally constant on the connected line `ℝ`, giving `S(2π) = S(0)`.
- Because `q(2π) = 1`, we have `S(0) = id` while `S(2π) = exp(-iπ) • id = -id`, contradiction.
-/

namespace OMA.D_arxiv_2003_12732

open Filter Topology
open scoped BigOperators ENNReal
open OMA.S_arxiv_2003_12732

private noncomputable abbrev H := lp (fun _ : ℤ => ℂ) 2

private noncomputable def phase (t : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (((t * (n : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma norm_exp_real_mul_I (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 := by
  have hsq : ‖Complex.exp ((r : ℂ) * Complex.I)‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have := Real.cos_sq_add_sin_sq r
    linarith [sq (Real.cos r), sq (Real.sin r)]
  nlinarith [norm_nonneg (Complex.exp ((r : ℂ) * Complex.I))]

private lemma norm_phase (t : ℝ) (n : ℤ) : ‖phase t n‖ = 1 :=
  norm_exp_real_mul_I (t * (n : ℝ))

private lemma phase_zero (n : ℤ) : phase 0 n = 1 := by
  unfold phase; simp

private lemma phase_add (s t : ℝ) (n : ℤ) : phase (s + t) n = phase s n * phase t n := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phase_two_pi (n : ℤ) : phase (2 * Real.pi) n = 1 := by
  unfold phase
  have h : (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma lp_norm_sq (f : H) : ‖f‖ ^ 2 = ∑' n : ℤ, ‖f n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  simpa using h

private lemma lp_summable_sq (f : H) : Summable (fun n : ℤ => ‖f n‖ ^ 2) := by
  have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa using h

private lemma memℓp_of_summable_sq {g : ℤ → ℂ} (hg : Summable (fun n : ℤ => ‖g n‖ ^ 2)) :
    Memℓp g 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simpa using hg

private noncomputable def qMap (t : ℝ) (f : H) : H :=
  ⟨fun n => phase t n * f n, memℓp_of_summable_sq <| by
    have h : (fun n : ℤ => ‖phase t n * f n‖ ^ 2) = fun n : ℤ => ‖f n‖ ^ 2 := by
      funext n; rw [norm_mul, norm_phase, one_mul]
    rw [h]
    exact lp_summable_sq f⟩

private lemma qMap_apply (t : ℝ) (f : H) (n : ℤ) : qMap t f n = phase t n * f n := rfl

private lemma norm_qMap (t : ℝ) (f : H) : ‖qMap t f‖ = ‖f‖ := by
  have hsq : ‖qMap t f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [lp_norm_sq, lp_norm_sq]
    congr 1; funext n
    rw [qMap_apply, norm_mul, norm_phase, one_mul]
  nlinarith [norm_nonneg (qMap t f), norm_nonneg f]

private noncomputable def qU (t : ℝ) : Unitary H where
  toFun := qMap t
  invFun := qMap (-t)
  map_add' f g := by ext n; simp [qMap_apply, mul_add]
  map_smul' c f := by ext n; simp [qMap_apply]; ring
  left_inv f := by
    ext n
    simp only [qMap_apply, ← mul_assoc, ← phase_add, neg_add_cancel, phase_zero, one_mul]
  right_inv f := by
    ext n
    simp only [qMap_apply, ← mul_assoc, ← phase_add, add_neg_cancel, phase_zero, one_mul]
  norm_map' := norm_qMap t

private lemma qU_apply (t : ℝ) (f : H) (n : ℤ) : qU t f n = phase t n * f n := rfl

private lemma qU_zero : qU 0 = 1 := by
  ext f n
  simp [qU_apply, phase_zero]

private lemma qU_two_pi : qU (2 * Real.pi) = 1 := by
  ext f n
  simp [qU_apply, phase_two_pi]

private lemma qU_neg_two_pi : qU (-(2 * Real.pi)) = 1 := by
  ext f n
  have h : phase (-(2 * Real.pi)) n = 1 := by
    have h1 := phase_add (2 * Real.pi) (-(2 * Real.pi)) n
    rw [add_neg_cancel, phase_zero, phase_two_pi, one_mul] at h1
    exact h1.symm
  simp [qU_apply, h]

private lemma qU_add (s t : ℝ) : qU (s + t) = qU s * qU t := by
  ext f n
  simp [qU_apply, LinearIsometryEquiv.coe_mul, Function.comp_apply, phase_add, mul_assoc]

private noncomputable def qCoord : Coordinates 1 H where
  toFun k := qU ((Multiplicative.toAdd k) 0)
  map_one' := by simpa using qU_zero
  map_mul' a b := by
    change qU ((Multiplicative.toAdd a + Multiplicative.toAdd b) 0) = _
    simpa [PiLp.add_apply] using qU_add ((Multiplicative.toAdd a) 0) ((Multiplicative.toAdd b) 0)

private lemma qU_continuous_apply (f : H) : Continuous (fun t : ℝ => qU t f) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hs := lp_summable_sq f
  have hsum_tend := hs.hasSum
  rw [HasSum] at hsum_tend
  change Tendsto (fun s : Finset ℤ => ∑ b ∈ s, ‖f b‖ ^ 2) atTop (𝓝 (∑' b : ℤ, ‖f b‖ ^ 2)) at hsum_tend
  rw [Metric.tendsto_atTop] at hsum_tend
  obtain ⟨S, hS⟩ := hsum_tend (ε ^ 2 / 8) (by positivity)
  have htail : ∑' n : ℤ, (if n ∈ S then (0 : ℝ) else ‖f n‖ ^ 2) < ε ^ 2 / 8 := by
    have hcompl : (∑ n ∈ S, ‖f n‖ ^ 2) + ∑' n : ℤ, (if n ∈ S then (0 : ℝ) else ‖f n‖ ^ 2) =
        ∑' n : ℤ, ‖f n‖ ^ 2 := by
      have h1 : Summable (fun n : ℤ => if n ∈ S then ‖f n‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := S) fun n hn => by simp [hn]
      have h2 : Summable (fun n : ℤ => if n ∈ S then (0 : ℝ) else ‖f n‖ ^ 2) :=
        hs.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => by split_ifs <;> [positivity; exact le_rfl])
      have hfin : ∑ n ∈ S, ‖f n‖ ^ 2 = ∑ n ∈ S, (if n ∈ S then ‖f n‖ ^ 2 else 0) :=
        Finset.sum_congr rfl fun n hn => by simp [hn]
      have htsum : (∑' n : ℤ, if n ∈ S then ‖f n‖ ^ 2 else 0) =
          ∑ n ∈ S, (if n ∈ S then ‖f n‖ ^ 2 else 0) :=
        tsum_eq_sum (s := S) fun n hn => by simp [hn]
      rw [hfin, ← htsum, ← h1.tsum_add h2]
      congr 1; funext n; split_ifs <;> simp
    have hd := hS S le_rfl
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hfin_cont : Continuous (fun t : ℝ => ∑ n ∈ S, ‖(phase t n - phase t₀ n) * f n‖ ^ 2) := by
    apply continuous_finsetSum
    intro n _
    have hp : Continuous (fun t : ℝ => phase t n) := by
      unfold phase
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)
    exact (((hp.sub continuous_const).mul continuous_const).norm).pow 2
  have hfin_at : ContinuousAt (fun t : ℝ => ∑ n ∈ S, ‖(phase t n - phase t₀ n) * f n‖ ^ 2) t₀ :=
    hfin_cont.continuousAt
  rw [Metric.continuousAt_iff] at hfin_at
  obtain ⟨δ, hδ, hδ_lt⟩ := hfin_at (ε ^ 2 / 2) (by positivity)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hfin_zero : ∑ n ∈ S, ‖(phase t₀ n - phase t₀ n) * f n‖ ^ 2 = 0 := by
    simp
  have hfin_bound : ∑ n ∈ S, ‖(phase t n - phase t₀ n) * f n‖ ^ 2 < ε ^ 2 / 2 := by
    have h1 := hδ_lt ht
    rw [hfin_zero, Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
    exact h1
  have hsq_lt : ‖qU t f - qU t₀ f‖ ^ 2 < ε ^ 2 := by
    rw [lp_norm_sq]
    have hfn : (fun n : ℤ => ‖(qU t f - qU t₀ f) n‖ ^ 2) =
        fun n : ℤ => ‖(phase t n - phase t₀ n) * f n‖ ^ 2 := by
      funext n
      change ‖qU t f n - qU t₀ f n‖ ^ 2 = _
      rw [qU_apply, qU_apply, ← sub_mul]
    rw [hfn]
    have hs_diff : Summable (fun n : ℤ => ‖(phase t n - phase t₀ n) * f n‖ ^ 2) := by
      rw [← hfn]; exact lp_summable_sq (qU t f - qU t₀ f)
    have h1 : Summable (fun n : ℤ => if n ∈ S then ‖(phase t n - phase t₀ n) * f n‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := S) fun n hn => by simp [hn]
    have h2 : Summable (fun n : ℤ => if n ∈ S then (0 : ℝ) else ‖(phase t n - phase t₀ n) * f n‖ ^ 2) :=
      hs_diff.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by split_ifs <;> [positivity; exact le_rfl])
    have hsplit : (∑' n : ℤ, ‖(phase t n - phase t₀ n) * f n‖ ^ 2) =
        (∑ n ∈ S, ‖(phase t n - phase t₀ n) * f n‖ ^ 2) +
          ∑' n : ℤ, (if n ∈ S then (0 : ℝ) else ‖(phase t n - phase t₀ n) * f n‖ ^ 2) := by
      have hfin_eq : ∑ n ∈ S, ‖(phase t n - phase t₀ n) * f n‖ ^ 2 =
          ∑' n : ℤ, (if n ∈ S then ‖(phase t n - phase t₀ n) * f n‖ ^ 2 else 0) := by
        rw [tsum_eq_sum (s := S) (fun n hn => by simp [hn])]
        exact Finset.sum_congr rfl fun n hn => by simp [hn]
      rw [hfin_eq, ← h1.tsum_add h2]
      congr 1; funext n; split_ifs <;> simp
    have htail_le : (∑' n : ℤ, (if n ∈ S then (0 : ℝ) else ‖(phase t n - phase t₀ n) * f n‖ ^ 2)) ≤
        4 * ∑' n : ℤ, (if n ∈ S then (0 : ℝ) else ‖f n‖ ^ 2) := by
      rw [← tsum_mul_left]
      have h3 : Summable (fun n : ℤ => if n ∈ S then (0 : ℝ) else ‖f n‖ ^ 2) :=
        hs.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => by split_ifs <;> [positivity; exact le_rfl])
      refine h2.tsum_le_tsum (fun n => ?_) (h3.mul_left 4)
      split_ifs
      · simp
      · rw [norm_mul, mul_pow]
        have hph : ‖phase t n - phase t₀ n‖ ≤ 2 := by
          calc ‖phase t n - phase t₀ n‖ ≤ ‖phase t n‖ + ‖phase t₀ n‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_phase, norm_phase]; norm_num
        have hph2 : ‖phase t n - phase t₀ n‖ ^ 2 ≤ 4 := by
          nlinarith [norm_nonneg (phase t n - phase t₀ n)]
        exact mul_le_mul_of_nonneg_right hph2 (sq_nonneg _)
    linarith
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (qU t f - qU t₀ f)]

private lemma qCoord_strongly_continuous (f : H) :
    Continuous (fun k : EuclideanSpace ℝ (Fin 1) => qCoord (Multiplicative.ofAdd k) f) :=
  (qU_continuous_apply f).comp (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)

/-! ### Bilateral shift `shift : Unitary H` and shift-invariance commutativity -/

private noncomputable def shiftMap (m : ℤ) (f : H) : H :=
  ⟨fun n => f (n - m), memℓp_of_summable_sq <| by
    exact (Equiv.subRight m).summable_iff.mpr (lp_summable_sq f)⟩

private lemma shiftMap_apply (m : ℤ) (f : H) (n : ℤ) : shiftMap m f n = f (n - m) := rfl

private lemma norm_shiftMap (m : ℤ) (f : H) : ‖shiftMap m f‖ = ‖f‖ := by
  have hsq : ‖shiftMap m f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [lp_norm_sq, lp_norm_sq]
    exact (Equiv.subRight m).tsum_eq (fun n : ℤ => ‖f n‖ ^ 2)
  nlinarith [norm_nonneg (shiftMap m f), norm_nonneg f]

private noncomputable def shiftU : Unitary H where
  toFun := shiftMap 1
  invFun := shiftMap (-1)
  map_add' f g := by ext n; rfl
  map_smul' c f := by ext n; rfl
  left_inv f := by ext n; simp [shiftMap_apply]
  right_inv f := by ext n; simp [shiftMap_apply]
  norm_map' := norm_shiftMap 1

private lemma shiftU_apply (f : H) (n : ℤ) : shiftU f n = f (n - 1) := rfl
private lemma shiftU_symm_apply (f : H) (n : ℤ) : shiftU.symm f n = f (n + 1) := by
  change f (n - (-1)) = f (n + 1); rw [sub_neg_eq_add]

private lemma qU_conj_shiftU (t : ℝ) :
    (qU t * shiftU * qU (-t)).toLinearIsometry.toContinuousLinearMap =
      phase t 1 • shiftU.toLinearIsometry.toContinuousLinearMap := by
  ext f n
  change qU t (shiftU (qU (-t) f)) n = phase t 1 * shiftU f n
  rw [qU_apply, shiftU_apply, qU_apply, shiftU_apply]
  have hp : phase t n * phase (-t) (n - 1) = phase t 1 := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc phase t n * (phase (-t) (n - 1) * f (n - 1))
      = (phase t n * phase (-t) (n - 1)) * f (n - 1) := by ring
    _ = phase t 1 * f (n - 1) := by rw [hp]

private lemma shiftU_uniform : IsUniform qCoord shiftU := by
  unfold IsUniform
  have heq : (fun k : EuclideanSpace ℝ (Fin 1) =>
      (qCoord (Multiplicative.ofAdd k) * shiftU * qCoord (Multiplicative.ofAdd (-k))).toLinearIsometry.toContinuousLinearMap) =
      fun k : EuclideanSpace ℝ (Fin 1) => phase (k 0) 1 • shiftU.toLinearIsometry.toContinuousLinearMap := by
    funext k
    change (qU (k 0) * shiftU * qU ((-k) 0)).toLinearIsometry.toContinuousLinearMap = _
    have hneg : (-k) 0 = -(k 0) := rfl
    rw [hneg, qU_conj_shiftU]
  rw [heq]
  have hp : Continuous (fun k : EuclideanSpace ℝ (Fin 1) => phase (k 0) 1) := by
    unfold phase
    have h0 : Continuous (fun k : EuclideanSpace ℝ (Fin 1) => k 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (h0.mul continuous_const)).mul continuous_const)
  exact hp.smul continuous_const

private noncomputable def eVec (m : ℤ) : H := lp.single 2 m (1 : ℂ)

private lemma shiftMap_eVec (m : ℤ) : shiftMap m (eVec 0) = eVec m := by
  ext n
  rw [shiftMap_apply]
  unfold eVec
  by_cases h : n = m
  · subst h; simp [lp.single_apply_self]
  · have h' : n - m ≠ 0 := sub_ne_zero.mpr h
    rw [lp.single_apply_ne 2 0 1 h', lp.single_apply_ne 2 m 1 h]

private lemma shiftMap_zero (f : H) : shiftMap 0 f = f := by
  ext n; simp [shiftMap_apply]

private lemma shiftMap_add (a b : ℤ) (f : H) : shiftMap (a + b) f = shiftMap a (shiftMap b f) := by
  ext n; simp [shiftMap_apply, sub_sub, add_comm]

private lemma comm_shiftMap {A : H →L[ℂ] H}
    (hA : A.comp shiftU.toLinearIsometry.toContinuousLinearMap =
      shiftU.toLinearIsometry.toContinuousLinearMap.comp A)
    (m : ℤ) (f : H) : A (shiftMap m f) = shiftMap m (A f) := by
  have h1 : ∀ g : H, A (shiftMap 1 g) = shiftMap 1 (A g) := fun g =>
    congrArg (fun L : H →L[ℂ] H => L g) hA
  have hm1 : ∀ g : H, A (shiftMap (-1) g) = shiftMap (-1) (A g) := by
    intro g
    have hg : shiftMap 1 (shiftMap (-1) g) = g := by
      rw [← shiftMap_add]; simp [shiftMap_zero]
    have h2 : shiftMap 1 (A (shiftMap (-1) g)) = A g := by
      rw [← h1, hg]
    calc A (shiftMap (-1) g) = shiftMap (-1) (shiftMap 1 (A (shiftMap (-1) g))) := by
          rw [← shiftMap_add]; simp [shiftMap_zero]
      _ = shiftMap (-1) (A g) := by rw [h2]
  induction m using Int.induction_on with
  | zero => simp [shiftMap_zero]
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, shiftMap_add, shiftMap_add, h1, ih]
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), shiftMap_add, shiftMap_add, hm1, ih]

private lemma hasSum_eVec (f : H) : HasSum (fun m : ℤ => f m • eVec m) f := by
  have h := lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top f
  convert h using 1
  funext m
  ext n
  unfold eVec
  by_cases hnm : n = m
  · subst hnm; simp
  · simp [Pi.single_eq_of_ne hnm]

private lemma inner_eVec (r : ℤ) (f : H) : inner ℂ (eVec r) f = f r := by
  unfold eVec
  rw [lp.inner_single_left]
  simp

private lemma shift_comm_comm {A B : H →L[ℂ] H}
    (hA : A.comp shiftU.toLinearIsometry.toContinuousLinearMap =
      shiftU.toLinearIsometry.toContinuousLinearMap.comp A)
    (hB : B.comp shiftU.toLinearIsometry.toContinuousLinearMap =
      shiftU.toLinearIsometry.toContinuousLinearMap.comp B) :
    A.comp B = B.comp A := by
  have hAB0 : A (B (eVec 0)) = B (A (eVec 0)) := by
    ext r
    have hsum1 : HasSum (fun m : ℤ => B (eVec 0) m * A (eVec 0) (r - m)) (A (B (eVec 0)) r) := by
      have h0 := (hasSum_eVec (B (eVec 0))).map ((innerSL ℂ (eVec r)).comp A)
        ((innerSL ℂ (eVec r)).comp A).continuous
      have hf : (⇑((innerSL ℂ (eVec r)).comp A) ∘ fun m : ℤ => B (eVec 0) m • eVec m) =
          fun m : ℤ => B (eVec 0) m * A (eVec 0) (r - m) := by
        funext m
        simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_smul,
          innerSL_apply_apply, inner_eVec, smul_eq_mul]
        rw [← shiftMap_eVec m, comm_shiftMap hA m (eVec 0), shiftMap_apply]
      have ha : ((innerSL ℂ (eVec r)).comp A) (B (eVec 0)) = A (B (eVec 0)) r := by
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_eVec]
      rwa [hf, ha] at h0
    have hsum2 : HasSum (fun m : ℤ => A (eVec 0) m * B (eVec 0) (r - m)) (B (A (eVec 0)) r) := by
      have h0 := (hasSum_eVec (A (eVec 0))).map ((innerSL ℂ (eVec r)).comp B)
        ((innerSL ℂ (eVec r)).comp B).continuous
      have hf : (⇑((innerSL ℂ (eVec r)).comp B) ∘ fun m : ℤ => A (eVec 0) m • eVec m) =
          fun m : ℤ => A (eVec 0) m * B (eVec 0) (r - m) := by
        funext m
        simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_smul,
          innerSL_apply_apply, inner_eVec, smul_eq_mul]
        rw [← shiftMap_eVec m, comm_shiftMap hB m (eVec 0), shiftMap_apply]
      have ha : ((innerSL ℂ (eVec r)).comp B) (A (eVec 0)) = B (A (eVec 0)) r := by
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_eVec]
      rwa [hf, ha] at h0
    rw [← hsum1.tsum_eq, ← hsum2.tsum_eq]
    rw [← (Equiv.subLeft r).tsum_eq (fun m : ℤ => A (eVec 0) m * B (eVec 0) (r - m))]
    congr 1; funext m
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    ring
  have hABm : ∀ m : ℤ, A (B (eVec m)) = B (A (eVec m)) := by
    intro m
    rw [← shiftMap_eVec m, comm_shiftMap hB, comm_shiftMap hA, hAB0,
      ← comm_shiftMap hB, ← comm_shiftMap hA]
  apply ContinuousLinearMap.ext
  intro f
  simp only [ContinuousLinearMap.comp_apply]
  have hs1 := (hasSum_eVec f).map (A.comp B) (A.comp B).continuous
  have hs2 := (hasSum_eVec f).map (B.comp A) (B.comp A).continuous
  have hfn : (⇑(A.comp B) ∘ fun m : ℤ => f m • eVec m) =
      (⇑(B.comp A) ∘ fun m : ℤ => f m • eVec m) := by
    funext m
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_smul, hABm m]
  rw [hfn] at hs1
  exact hs1.unique hs2

private lemma clm_involution_eq_of_close {A B : H →L[ℂ] H}
    (hA2 : A.comp A = ContinuousLinearMap.id ℂ H)
    (hB2 : B.comp B = ContinuousLinearMap.id ℂ H)
    (hAB : A.comp B = B.comp A)
    (hBn : ‖B‖ ≤ 1) (hclose : ‖A - B‖ < 2) : A = B := by
  let P : H →L[ℂ] H := ((1 : ℂ) / 2) • (ContinuousLinearMap.id ℂ H - A.comp B)
  have hP_idemp : P.comp P = P := by
    have hsq12 : (A.comp B).comp (A.comp B) = ContinuousLinearMap.id ℂ H := by
      calc (A.comp B).comp (A.comp B)
          = A.comp ((B.comp A).comp B) := by simp only [ContinuousLinearMap.comp_assoc]
        _ = A.comp ((A.comp B).comp B) := by rw [← hAB]
        _ = (A.comp A).comp (B.comp B) := by simp only [ContinuousLinearMap.comp_assoc]
        _ = ContinuousLinearMap.id ℂ H := by
              rw [hA2, hB2]; apply ContinuousLinearMap.ext; intro f; rfl
    apply ContinuousLinearMap.ext
    intro f
    dsimp only [P]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, map_smul, map_sub]
    have hsq_f := congrArg (fun L : H →L[ℂ] H => L f) hsq12
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hsq_f
    rw [hsq_f]
    module
  have hP_alt : P = ((1 : ℂ) / 2) • ((B - A).comp B) := by
    apply ContinuousLinearMap.ext
    intro f
    dsimp only [P]
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    have h2 := congrArg (fun L : H →L[ℂ] H => L f) hB2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
    rw [h2]
  have hP_norm : ‖P‖ < 1 := by
    rw [hP_alt, norm_smul]
    have hhalf : ‖((1 : ℂ) / 2)‖ = (1 : ℝ) / 2 := by norm_num
    rw [hhalf]
    have hcomp := ContinuousLinearMap.opNorm_comp_le (B - A) B
    have hsym : ‖B - A‖ = ‖A - B‖ := norm_sub_rev _ _
    have hle : ‖(B - A).comp B‖ ≤ ‖A - B‖ := by
      calc ‖(B - A).comp B‖
          ≤ ‖B - A‖ * ‖B‖ := hcomp
        _ ≤ ‖A - B‖ * 1 := by
              rw [hsym]; exact mul_le_mul_of_nonneg_left hBn (norm_nonneg _)
        _ = ‖A - B‖ := mul_one _
    linarith
  have hP_zero : P = 0 := by
    have hle : ‖P‖ ≤ ‖P‖ * ‖P‖ := by
      conv_lhs => rw [← hP_idemp]
      exact ContinuousLinearMap.opNorm_comp_le P P
    have hn0 : ‖P‖ = 0 := by nlinarith [norm_nonneg P]
    exact norm_eq_zero.mp hn0
  have h12 : A.comp B = ContinuousLinearMap.id ℂ H := by
    have h0 : ContinuousLinearMap.id ℂ H - A.comp B = 0 := by
      have h2 := congrArg (fun L : H →L[ℂ] H => (2 : ℂ) • L) hP_zero
      dsimp only [P] at h2
      rw [smul_smul, smul_zero] at h2
      norm_num at h2
      exact h2
    exact (sub_eq_zero.mp h0).symm
  calc A = A.comp (ContinuousLinearMap.id ℂ H) := by apply ContinuousLinearMap.ext; intro f; rfl
    _ = A.comp (B.comp B) := by rw [hB2]
    _ = (A.comp B).comp B := by simp only [ContinuousLinearMap.comp_assoc]
    _ = (ContinuousLinearMap.id ℂ H).comp B := by rw [h12]
    _ = B := by apply ContinuousLinearMap.ext; intro f; rfl

private theorem disproof_main : ¬ (type_of% @OMA.S_arxiv_2003_12732.main) := by
  intro hreal
  obtain ⟨v, hv1, _, hv_unif⟩ :=
    hreal 1 H qCoord qCoord_strongly_continuous shiftU shiftU_uniform
  let w : Unitary H := v (Multiplicative.ofAdd ((1 : ℝ) / 2))
  have hw_sq : w * w = shiftU := by
    dsimp only [w]
    rw [← map_mul, ← ofAdd_add]
    have hhalf : ((1 : ℝ) / 2) + ((1 : ℝ) / 2) = 1 := by norm_num
    rw [hhalf, hv1]
  have hw_comm_shift : w * shiftU = shiftU * w := by
    rw [← hw_sq, mul_assoc]
  let kvec : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => WithLp.toLp 2 (fun _ => t)
  have hkvec_cont : Continuous kvec := by
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp (continuous_pi fun _ => continuous_id)
  let W : ℝ → (H →L[ℂ] H) := fun t =>
    (qCoord (Multiplicative.ofAdd (kvec t)) * w * qCoord (Multiplicative.ofAdd (-kvec t))).toLinearIsometry.toContinuousLinearMap
  have hW_cont : Continuous W := (hv_unif ((1 : ℝ) / 2)).comp hkvec_cont
  have hW_eq : ∀ t : ℝ, W t = (qU t * w * qU (-t)).toLinearIsometry.toContinuousLinearMap := by
    intro t
    rfl
  let winvCLM : H →L[ℂ] H := w.symm.toLinearIsometry.toContinuousLinearMap
  let sCLM : H →L[ℂ] H := shiftU.toLinearIsometry.toContinuousLinearMap
  let sinvCLM : H →L[ℂ] H := shiftU.symm.toLinearIsometry.toContinuousLinearMap
  have hW_comm_s : ∀ t : ℝ, (W t).comp sCLM = sCLM.comp (W t) := by
    intro t
    apply ContinuousLinearMap.ext
    intro f
    rw [hW_eq t]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_mul, Function.comp_apply, sCLM]
    have hconj : ∀ g : H, qU t (shiftU (qU (-t) g)) = phase t 1 • shiftU g := fun g =>
      congrArg (fun L : H →L[ℂ] H => L g) (qU_conj_shiftU t)
    have hconj' : ∀ g : H, shiftU (qU (-t) g) = qU (-t) (phase t 1 • shiftU g) := by
      intro g
      have h1 := congrArg (fun x => qU (-t) x) (hconj g)
      have h2 : qU (-t) (qU t (shiftU (qU (-t) g))) = shiftU (qU (-t) g) := by
        change (qU (-t) * qU t) _ = _
        rw [← qU_add, neg_add_cancel, qU_zero]
        rfl
      rw [h2] at h1
      exact h1
    have hshift_w : ∀ g : H, w (shiftU g) = shiftU (w g) := fun g =>
      congrArg (fun U : Unitary H => U g) hw_comm_shift
    have hq_shift : ∀ g : H, qU (-t) (shiftU g) = phase (-t) 1 • shiftU (qU (-t) g) := by
      intro g
      have h1 := hconj' g
      have h2 := congrArg (fun x => phase (-t) 1 • x) h1
      have hph : phase (-t) 1 * phase t 1 = 1 := by
        rw [← phase_add, neg_add_cancel, phase_zero]
      simp only [map_smul, smul_smul, hph, one_smul] at h2
      exact h2.symm
    calc qU t (w (qU (-t) (shiftU f)))
        = qU t (w (phase (-t) 1 • shiftU (qU (-t) f))) := by rw [hq_shift]
      _ = phase (-t) 1 • qU t (w (shiftU (qU (-t) f))) := by simp only [map_smul]
      _ = phase (-t) 1 • qU t (shiftU (w (qU (-t) f))) := by rw [hshift_w]
      _ = phase (-t) 1 • qU t (shiftU (qU (-t) (qU t (w (qU (-t) f))))) := by
            congr 3
            change _ = (qU (-t) * qU t) _
            rw [← qU_add, neg_add_cancel, qU_zero]
            rfl
      _ = phase (-t) 1 • (phase t 1 • shiftU (qU t (w (qU (-t) f)))) := by rw [hconj]
      _ = shiftU (qU t (w (qU (-t) f))) := by
            rw [smul_smul, ← phase_add, neg_add_cancel, phase_zero, one_smul]
  have hwinv_comm_s : winvCLM.comp sCLM = sCLM.comp winvCLM := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, winvCLM, sCLM]
    apply w.injective
    have hshift_w : ∀ g : H, w (shiftU g) = shiftU (w g) := fun g =>
      congrArg (fun U : Unitary H => U g) hw_comm_shift
    rw [w.apply_symm_apply, hshift_w, w.apply_symm_apply]
  let T : ℝ → (H →L[ℂ] H) := fun t => (W t).comp winvCLM
  let Spath : ℝ → (H →L[ℂ] H) := fun t => Complex.exp (((-(t / 2) : ℝ) : ℂ) * Complex.I) • T t
  have hS_cont : Continuous Spath := by
    have hT : Continuous T :=
      ((ContinuousLinearMap.compL ℂ H H H).flip winvCLM).continuous.comp hW_cont
    have hexp : Continuous (fun t : ℝ => Complex.exp (((-(t / 2) : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ((continuous_id.div_const 2).neg)).mul continuous_const)
    exact hexp.smul hT
  have hS_comm_s : ∀ t : ℝ, (Spath t).comp sCLM = sCLM.comp (Spath t) := by
    intro t
    dsimp only [Spath, T]
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    congr 1
    rw [ContinuousLinearMap.comp_assoc, hwinv_comm_s, ← ContinuousLinearMap.comp_assoc,
      hW_comm_s t, ContinuousLinearMap.comp_assoc]
  have hS_comm : ∀ t₁ t₂ : ℝ, (Spath t₁).comp (Spath t₂) = (Spath t₂).comp (Spath t₁) :=
    fun t₁ t₂ => shift_comm_comm (hS_comm_s t₁) (hS_comm_s t₂)
  have hW_sq : ∀ t : ℝ, (W t).comp (W t) = phase t 1 • sCLM := by
    intro t
    rw [hW_eq t, ← qU_conj_shiftU t]
    apply ContinuousLinearMap.ext
    intro f
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    have hcancel : ∀ g : H, qU (-t) (qU t g) = g := by
      intro g
      change (qU (-t) * qU t) g = g
      rw [← qU_add, neg_add_cancel, qU_zero]; rfl
    rw [hcancel]
    have hww : ∀ g : H, w (w g) = shiftU g := fun g =>
      congrArg (fun U : Unitary H => U g) hw_sq
    rw [hww]
  have hwinv_sq : winvCLM.comp winvCLM = sinvCLM := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, winvCLM, sinvCLM]
    apply shiftU.injective
    rw [shiftU.apply_symm_apply]
    have hww : ∀ g : H, shiftU g = w (w g) := fun g =>
      (congrArg (fun U : Unitary H => U g) hw_sq).symm
    rw [hww, w.apply_symm_apply, w.apply_symm_apply]
  have hS_sq : ∀ t : ℝ, (Spath t).comp (Spath t) = ContinuousLinearMap.id ℂ H := by
    intro t
    have hW_winv : (W t).comp winvCLM = winvCLM.comp (W t) :=
      shift_comm_comm (hW_comm_s t) hwinv_comm_s
    have hT_sq : (T t).comp (T t) = phase t 1 • ContinuousLinearMap.id ℂ H := by
      dsimp only [T]
      calc ((W t).comp winvCLM).comp ((W t).comp winvCLM)
          = (W t).comp ((winvCLM.comp (W t)).comp winvCLM) := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = (W t).comp (((W t).comp winvCLM).comp winvCLM) := by rw [← hW_winv]
        _ = ((W t).comp (W t)).comp (winvCLM.comp winvCLM) := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = (phase t 1 • sCLM).comp sinvCLM := by rw [hW_sq t, hwinv_sq]
        _ = phase t 1 • (sCLM.comp sinvCLM) := ContinuousLinearMap.smul_comp _ _ _
        _ = phase t 1 • ContinuousLinearMap.id ℂ H := by
              congr 1; apply ContinuousLinearMap.ext; intro f
              simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
                LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
                sCLM, sinvCLM, shiftU.apply_symm_apply]
    dsimp only [Spath]
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hT_sq, smul_smul, smul_smul]
    have hsc : Complex.exp (((-(t / 2) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((-(t / 2) : ℝ) : ℂ) * Complex.I) * phase t 1) = 1 := by
      unfold phase
      rw [← Complex.exp_add, ← Complex.exp_add]
      have h0 : (((-(t / 2) : ℝ) : ℂ) * Complex.I) +
          ((((-(t / 2) : ℝ) : ℂ) * Complex.I) + (((t * ((1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I)) = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero]
    rw [mul_assoc, hsc, one_smul]
  have hS_norm : ∀ t : ℝ, ‖Spath t‖ ≤ 1 := by
    intro t
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    dsimp only [Spath, T]
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, norm_smul,
      norm_exp_real_mul_I, one_mul, one_mul, hW_eq t]
    simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.norm_map, winvCLM, le_rfl]
  have hS_eq_of_close : ∀ t₁ t₂ : ℝ, ‖Spath t₁ - Spath t₂‖ < 2 → Spath t₁ = Spath t₂ :=
    fun t₁ t₂ hclose => clm_involution_eq_of_close (hS_sq t₁) (hS_sq t₂) (hS_comm t₁ t₂) (hS_norm t₂) hclose
  have hS_loc : IsLocallyConstant Spath := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    have hball : Metric.ball (Spath t₀) 2 ∈ 𝓝 (Spath t₀) := Metric.ball_mem_nhds _ (by norm_num)
    filter_upwards [hS_cont.continuousAt.preimage_mem_nhds hball] with t ht
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at ht
    exact hS_eq_of_close t t₀ ht
  have hS_2pi_eq : Spath (2 * Real.pi) = Spath 0 :=
    hS_loc.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
  have hT_0 : T 0 = ContinuousLinearMap.id ℂ H := by
    dsimp only [T]
    rw [hW_eq 0, neg_zero, qU_zero, one_mul, mul_one]
    apply ContinuousLinearMap.ext
    intro f
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      winvCLM, w.apply_symm_apply]
  have hT_2pi : T (2 * Real.pi) = ContinuousLinearMap.id ℂ H := by
    dsimp only [T]
    rw [hW_eq (2 * Real.pi), qU_two_pi, qU_neg_two_pi, one_mul, mul_one]
    apply ContinuousLinearMap.ext
    intro f
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      winvCLM, w.apply_symm_apply]
  have hS_0 : Spath 0 = ContinuousLinearMap.id ℂ H := by
    dsimp only [Spath]
    rw [hT_0]
    simp
  have hS_2pi : Spath (2 * Real.pi) = (-1 : ℂ) • ContinuousLinearMap.id ℂ H := by
    dsimp only [Spath]
    rw [hT_2pi]
    have harg : (((-(2 * Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -((Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hS_2pi, hS_0] at hS_2pi_eq
  have hev := congrArg (fun L : H →L[ℂ] H => (L (eVec 0)) 0) hS_2pi_eq
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, eVec, lp.single_apply_self] at hev
  norm_num at hev

end OMA.D_arxiv_2003_12732

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2003_12732.main) :=
  OMA.D_arxiv_2003_12732.disproof_main
