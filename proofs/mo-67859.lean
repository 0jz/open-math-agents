import OMAStatements.S_mo_67859
import Mathlib

namespace OMA.W67859
open MeasureTheory Filter ProbabilityTheory OMA.S_mo_67859
open scoped NNReal Topology

noncomputable def C (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  fun i j => if i = 0 then (if j = 0 then 1 else -1)
    else (if j = 0 then -1 else if i = j then 2 else 1)

noncomputable def u (k : ℕ) : Fin (k+1) → ℝ := fun j => if j = 0 then (k:ℝ) + 1 else 1

noncomputable def g (z : ℝ) : ℕ → ℝ := fun j => if j = 0 then z else 0

noncomputable def φ (m : ℕ) (y : ℝ) : ℝ := max 0 (1 - |y| / ((m:ℝ) + 1))

theorem C_mulVec (k : ℕ) (x : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    (Matrix.mulVec (C k) x) i = if i = 0 then x 0 - ∑ j : Fin k, x j.succ
      else -x 0 + ∑ j : Fin k, x j.succ + x i := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, C]
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [Fin.succ_ne_zero, Finset.sum_neg_distrib, sub_eq_add_neg]
  · have : ∀ j : Fin k, (if i' = j then (2:ℝ) else 1) * x j.succ
        = x j.succ + if i' = j then x j.succ else 0 := by
      intro j; split_ifs <;> ring
    simp [Fin.succ_ne_zero, this, Finset.sum_add_distrib]
    ring

theorem C_nested (k : ℕ) (i j : Fin (k+1)) : C (k+1) i.castSucc j.castSucc = C k i j := by
  simp [C, Fin.castSucc_inj]

theorem C_posDef (k : ℕ) : (C k).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [Matrix.conjTranspose_apply, C, star_trivial]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, eq_comm (a := i) (b := j)]
  · intro x hx
    have key : star x ⬝ᵥ (Matrix.mulVec (C k) x)
        = (x 0 - ∑ j : Fin k, x j.succ) ^ 2 + ∑ j : Fin k, (x j.succ) ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_succ, C_mulVec, star_trivial, Fin.succ_ne_zero,
        if_true, if_false]
      have : ∀ j : Fin k, x j.succ * (-x 0 + ∑ j : Fin k, x j.succ + x j.succ)
          = (-x 0 + ∑ j : Fin k, x j.succ) * x j.succ + x j.succ ^ 2 := by intro; ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [key]
    by_cases h : ∀ j : Fin k, x j.succ = 0
    · have h0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        funext i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simpa using h0
        · simpa using h i'
      simp only [h, Finset.sum_const_zero, sub_zero]
      positivity
    · rw [not_forall] at h
      obtain ⟨j, hj⟩ := h
      have : 0 < ∑ j : Fin k, (x j.succ) ^ 2 :=
        Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩
      positivity

theorem C_u (k : ℕ) : Matrix.mulVec (C k) (u k) = fun i => if i = 0 then 1 else 0 := by
  funext i
  rw [C_mulVec]
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [u, Fin.succ_ne_zero]
  · have hu0 : u k 0 = (k:ℝ) + 1 := if_pos rfl
    have hus : ∀ j : Fin k, u k j.succ = 1 := fun j => if_neg (Fin.succ_ne_zero j)
    rw [if_neg (Fin.succ_ne_zero i'), if_neg (Fin.succ_ne_zero i'), hu0, hus]
    rw [Finset.sum_congr rfl (fun j _ => hus j), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

theorem theta_g (n : ℕ) (z : ℝ) : theta C 0 n (g z) = ((n:ℝ) + 1) * z := by
  have hdet : IsUnit (C n).det := (Matrix.isUnit_iff_isUnit_det _).1 (C_posDef n).isUnit
  have e : (fun j : Fin (n+1) => g z j.val) = z • Matrix.mulVec (C n) (u n) := by
    rw [C_u]
    funext j
    simp only [g, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = 0
    · subst hj; simp
    · have hv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj, hv]
  show (Matrix.mulVec (C n)⁻¹ (fun j : Fin (n+1) => g z j.val)) 0 = _
  rw [e, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  simp [u]; ring

theorem meas_g : Measurable g := by
  apply measurable_pi_lambda
  intro j
  unfold g
  by_cases h : j = 0
  · simp only [h, if_true]; exact measurable_id
  · simp only [h, if_false]; exact measurable_const

theorem meas_theta (n : ℕ) : Measurable (fun x : ℕ → ℝ => theta C 0 n x) := by
  unfold theta
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ (fun j _ => measurable_const.mul (measurable_pi_apply _))

theorem φ_nonneg (m : ℕ) (y : ℝ) : 0 ≤ φ m y := le_max_left _ _

theorem φ_le (m : ℕ) (y : ℝ) : φ m y ≤ 1 := by
  have : 0 ≤ |y| / ((m:ℝ) + 1) := by positivity
  exact max_le (by norm_num) (by linarith)

theorem φ_zero (m : ℕ) (y : ℝ) (h : (m:ℝ) + 1 ≤ |y|) : φ m y = 0 := by
  have hm : (0:ℝ) < (m:ℝ) + 1 := by positivity
  exact max_eq_left (sub_nonpos.2 ((one_le_div hm).2 h))

theorem φ_cont (m : ℕ) : Continuous (φ m) := by
  unfold φ
  fun_prop

theorem φ_norm (m : ℕ) (y : ℝ) : ‖φ m y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (φ_nonneg m y)]; exact φ_le m y

end OMA.W67859

open MeasureTheory Filter ProbabilityTheory OMA.S_mo_67859 OMA.W67859 in
open scoped NNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_67859.main := by
  refine ⟨(gaussianReal 0 1).map g, Measure.isProbabilityMeasure_map meas_g.aemeasurable, ?_,
    C, C_posDef, C_nested, 0, ?_⟩
  · intro k v
    have hm : Measurable (fun x : ℕ → ℝ => ∑ j : Fin (k+1), v j * x j.val) :=
      Finset.measurable_sum _ (fun j _ => measurable_const.mul (measurable_pi_apply _))
    rw [Measure.map_map hm meas_g]
    have e : (fun x : ℕ → ℝ => ∑ j : Fin (k+1), v j * x j.val) ∘ g = fun z => v 0 * z := by
      funext z
      simp only [Function.comp, g]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        have : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [this]
      · simp
    rw [e]
    have := gaussianReal_map_const_mul (μ := 0) (v := 1) (v 0)
    rw [mul_zero] at this
    exact ⟨_, this⟩
  · rintro ⟨ν, hν, hT⟩
    have hint : ∀ (f : BoundedContinuousFunction ℝ ℝ) (n : ℕ),
        ∫ x, f (theta C 0 n x) ∂((gaussianReal 0 1).map g)
          = ∫ z, f (((n:ℝ) + 1) * z) ∂(gaussianReal 0 1) := by
      intro f n
      have hi := integral_map (μ := gaussianReal 0 1) meas_g.aemeasurable
        (f := fun x : ℕ → ℝ => f (theta C 0 n x))
        (f.continuous.measurable.comp (meas_theta n)).aestronglyMeasurable
      rw [hi]
      simp only [theta_g]
    have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hae : ∀ᵐ z ∂(gaussianReal 0 1), z ≠ 0 := by
      have := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := gaussianReal 0 1) (0:ℝ))
      filter_upwards [this] with z hz
      simpa using hz
    have h0 : ∀ m : ℕ, ∫ y, φ m y ∂ν = 0 := by
      intro m
      have h1 := hT (BoundedContinuousFunction.ofNormedAddCommGroup (φ m) (φ_cont m) 1 (φ_norm m))
      simp only [hint] at h1
      simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h1
      have h2 : Tendsto (fun n : ℕ => ∫ z, φ m (((n:ℝ) + 1) * z) ∂(gaussianReal 0 1)) atTop
          (𝓝 (∫ z, (0:ℝ) ∂(gaussianReal 0 1))) := by
        apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
        · intro n
          exact ((φ_cont m).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        · exact integrable_const _
        · intro n
          exact Eventually.of_forall (fun z => φ_norm m _)
        · filter_upwards [hae] with z hz
          apply tendsto_const_nhds.congr'
          obtain ⟨N, hN⟩ := exists_nat_gt (((m:ℝ) + 1) / |z|)
          filter_upwards [eventually_ge_atTop N] with n hn
          symm
          apply φ_zero
          have hz' : 0 < |z| := abs_pos.2 hz
          rw [div_lt_iff₀ hz'] at hN
          have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
          rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)]
          nlinarith
      rw [integral_zero] at h2
      exact tendsto_nhds_unique h1 h2
    have h3 : Tendsto (fun m : ℕ => ∫ y, φ m y ∂ν) atTop (𝓝 (∫ y, (1:ℝ) ∂ν)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      · intro m
        exact (φ_cont m).aestronglyMeasurable
      · exact integrable_const _
      · intro m
        exact Eventually.of_forall (fun y => φ_norm m y)
      · refine Eventually.of_forall (fun y => ?_)
        have t1 : Tendsto (fun m : ℕ => |y| / ((m:ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        have t2 := (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ))).max
          ((tendsto_const_nhds (x := (1:ℝ))).sub t1)
        simpa [φ] using t2
    simp only [h0, integral_const, smul_eq_mul, mul_one] at h3
    have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
    simp at h4
