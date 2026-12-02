import OMAStatements.S_mo_419359
import Mathlib

namespace W248_419359

open MeasureTheory

noncomputable def g (t : ℝ) : ℝ := (1 + t) / (1 + t ^ 2)
noncomputable def k (t : ℝ) : ℝ := (1 + t ^ 2)⁻¹
noncomputable def g' (t : ℝ) : ℝ := (1 * (1 + t ^ 2) - (1 + t) * (2 * t)) / (1 + t ^ 2) ^ 2
noncomputable def k' (t : ℝ) : ℝ := -(2 * t) / (1 + t ^ 2) ^ 2

lemma pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

lemma hasDerivAt_den (t : ℝ) : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
  simpa using ((hasDerivAt_pow 2 t).const_add 1)

lemma hasDerivAt_g (t : ℝ) : HasDerivAt g (g' t) t :=
  ((hasDerivAt_id t).const_add 1).div (hasDerivAt_den t) (pos t).ne'

lemma hasDerivAt_k (t : ℝ) : HasDerivAt k (k' t) t :=
  (hasDerivAt_den t).inv (pos t).ne'

lemma k_nonneg (t : ℝ) : 0 ≤ k t := inv_nonneg.2 (pos t).le

lemma k_le_one (t : ℝ) : k t ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])

lemma k_sq (t : ℝ) : k t ^ 2 ≤ k t := by
  nlinarith [k_nonneg t, k_le_one t]

lemma g_sq (t : ℝ) : g t ^ 2 ≤ 2 * k t := by
  have hp := pos t
  unfold g k
  rw [div_pow, div_le_iff₀ (by positivity)]
  have : 2 * (1 + t ^ 2)⁻¹ * (1 + t ^ 2) ^ 2 = 2 * (1 + t ^ 2) := by
    field_simp
  rw [this]; nlinarith [sq_nonneg (t - 1)]

lemma g'_sq (t : ℝ) : g' t ^ 2 ≤ 4 * k t := by
  have hp := pos t
  unfold g' k
  rw [div_pow, div_le_iff₀ (by positivity)]
  have : 4 * (1 + t ^ 2)⁻¹ * ((1 + t ^ 2) ^ 2) ^ 2 = 4 * (1 + t ^ 2) ^ 3 := by
    field_simp
  rw [this]
  have h1 : (1 * (1 + t ^ 2) - (1 + t) * (2 * t)) ^ 2 ≤ 4 * (1 + t ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1), sq_nonneg t]
  nlinarith [sq_nonneg t]

lemma k'_sq (t : ℝ) : k' t ^ 2 ≤ k t := by
  have hp := pos t
  unfold k' k
  rw [div_pow, div_le_iff₀ (by positivity)]
  have : (1 + t ^ 2)⁻¹ * ((1 + t ^ 2) ^ 2) ^ 2 = (1 + t ^ 2) ^ 3 := by
    field_simp
  rw [this]
  have h1 : (-(2 * t)) ^ 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]
  nlinarith [sq_nonneg t]

lemma continuous_g : Continuous g := by
  unfold g; exact Continuous.div (by fun_prop) (by fun_prop) (fun t => (pos t).ne')

lemma continuous_k : Continuous k := by
  unfold k; exact Continuous.inv₀ (by fun_prop) (fun t => (pos t).ne')

lemma contDiff_g : ContDiff ℝ (⊤ : ℕ∞) g := by
  unfold g; exact ContDiff.div (by fun_prop) (by fun_prop) (fun t => (pos t).ne')

lemma contDiff_k : ContDiff ℝ (⊤ : ℕ∞) k := by
  unfold k; exact ContDiff.inv (by fun_prop) (fun t => (pos t).ne')

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def u (x : E3) : ℝ := g (x 0) * k (x 1) * k (x 2)

noncomputable def K (x : E3) : ℝ := k (x 0) * k (x 1) * k (x 2)

lemma integrable_K : Integrable K := by
  have hk : Integrable k := by
    show Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹); exact integrable_inv_one_add_sq
  have h := Integrable.fintype_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
    (f := fun _ => k) (fun _ => hk)
  have h2 := ((PiLp.volume_preserving_ofLp (ι := Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding).2 h
  refine h2.congr (ae_of_all _ fun x => ?_)
  simp [K, Fin.prod_univ_three, mul_assoc]


lemma u_smooth : ContDiff ℝ (⊤ : ℕ∞) u := by
  unfold u
  have h0 := contDiff_g.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 := contDiff_k.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 := contDiff_k.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (h0.mul h1).mul h2

lemma u_cont : Continuous u := u_smooth.continuous

lemma u_sq : Integrable (fun x => u x ^ 2) := by
  refine (integrable_K.const_mul 2).mono' (u_cont.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  unfold u K
  have a := g_sq (x 0)
  have b := k_sq (x 1)
  have c := k_sq (x 2)
  have b0 := k_nonneg (x 1)
  have c0 := k_nonneg (x 2)
  have a0 := k_nonneg (x 0)
  rw [mul_pow, mul_pow]
  calc g (x 0) ^ 2 * k (x 1) ^ 2 * k (x 2) ^ 2 ≤ (2 * k (x 0)) * k (x 1) * k (x 2) := by
        gcongr
    _ = 2 * (k (x 0) * k (x 1) * k (x 2)) := by ring

lemma proj_norm (i : Fin 3) : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    rw [one_mul]; exact PiLp.norm_apply_le x i)

lemma fderiv_bound (x : E3) : ‖fderiv ℝ u x‖ ^ 2 ≤ 24 * K x := by
  have hA := (hasDerivAt_g (x 0)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have hB := (hasDerivAt_k (x 1)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have hC := (hasDerivAt_k (x 2)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hu := (hA.mul hB).mul hC
  have he : u = (g ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) *
      (k ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) *
      (k ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) := rfl
  rw [he, hu.fderiv]
  simp only [Function.comp_apply, Pi.mul_apply, PiLp.proj_apply]
  set a1 := g (x 0); set b1 := k (x 1); set c1 := k (x 2)
  set a2 := g' (x 0); set b2 := k' (x 1); set c2 := k' (x 2)
  have n0 := proj_norm 0
  have n1 := proj_norm 1
  have n2 := proj_norm 2
  have hS : ‖(a1 * b1) • (c2 • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) +
      c1 • (a1 • (b2 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) +
        b1 • (a2 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)))‖ ≤
      |a1 * b1 * c2| + |c1 * a1 * b2| + |c1 * b1 * a2| := by
    refine (norm_add_le _ _).trans ?_
    rw [add_assoc]
    gcongr
    · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have := abs_nonneg (a1 * b1 * c2)
      calc |a1| * |b1| * (|c2| * ‖EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)‖)
          ≤ |a1| * |b1| * (|c2| * 1) := by gcongr
        _ = |a1| * |b1| * |c2| := by ring
    · rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans ?_
      rw [norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul]
      have h1 : |b2| * ‖EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)‖ ≤ |b2| := by
        nlinarith [abs_nonneg b2, norm_nonneg (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))]
      have h0 : |a2| * ‖EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)‖ ≤ |a2| := by
        nlinarith [abs_nonneg a2, norm_nonneg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))]
      have := abs_nonneg c1
      have := abs_nonneg a1
      have := abs_nonneg b1
      calc |c1| * (|a1| * (|b2| * ‖EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)‖) +
            |b1| * (|a2| * ‖EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)‖))
          ≤ |c1| * (|a1| * |b2| + |b1| * |a2|) := by gcongr
        _ = |c1| * |a1| * |b2| + |c1| * |b1| * |a2| := by ring
  have hX : (|a1 * b1 * c2| + |c1 * a1 * b2| + |c1 * b1 * a2|) ^ 2 ≤
      3 * ((a1 * b1 * c2) ^ 2 + (c1 * a1 * b2) ^ 2 + (c1 * b1 * a2) ^ 2) := by
    have e1 := sq_abs (a1 * b1 * c2)
    have e2 := sq_abs (c1 * a1 * b2)
    have e3 := sq_abs (c1 * b1 * a2)
    nlinarith [sq_nonneg (|a1 * b1 * c2| - |c1 * a1 * b2|),
      sq_nonneg (|a1 * b1 * c2| - |c1 * b1 * a2|), sq_nonneg (|c1 * a1 * b2| - |c1 * b1 * a2|)]
  have ga := g_sq (x 0); have ga' := g'_sq (x 0)
  have kb := k_sq (x 1); have kb' := k'_sq (x 1)
  have kc := k_sq (x 2); have kc' := k'_sq (x 2)
  have k0 := k_nonneg (x 0); have k1 := k_nonneg (x 1); have k2 := k_nonneg (x 2)
  have t1 : (a1 * b1 * c2) ^ 2 ≤ 2 * K x := by
    rw [mul_pow, mul_pow]
    calc a1 ^ 2 * b1 ^ 2 * c2 ^ 2 ≤ (2 * k (x 0)) * k (x 1) * k (x 2) := by gcongr
      _ = 2 * K x := by unfold K; ring
  have t2 : (c1 * a1 * b2) ^ 2 ≤ 2 * K x := by
    rw [mul_pow, mul_pow]
    calc c1 ^ 2 * a1 ^ 2 * b2 ^ 2 ≤ k (x 2) * (2 * k (x 0)) * k (x 1) := by gcongr
      _ = 2 * K x := by unfold K; ring
  have t3 : (c1 * b1 * a2) ^ 2 ≤ 4 * K x := by
    rw [mul_pow, mul_pow]
    calc c1 ^ 2 * b1 ^ 2 * a2 ^ 2 ≤ k (x 2) * k (x 1) * (4 * k (x 0)) := by gcongr
      _ = 4 * K x := by unfold K; ring
  calc _ ≤ (|a1 * b1 * c2| + |c1 * a1 * b2| + |c1 * b1 * a2|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hS 2
    _ ≤ 3 * ((a1 * b1 * c2) ^ 2 + (c1 * a1 * b2) ^ 2 + (c1 * b1 * a2) ^ 2) := hX
    _ ≤ 24 * K x := by linarith

lemma du_sq : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) := by
  refine (integrable_K.const_mul 24).mono'
    ((u_smooth.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact fderiv_bound x

end W248_419359

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419359.main) := by
  intro H
  obtain ⟨v, hrad, hv2, hle⟩ := H W248_419359.u W248_419359.u_smooth W248_419359.u_sq
    W248_419359.du_sq
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (fun r : ℝ => W248_419359.g r ^ 2) ‖x‖) := by
    refine hv2.integrable_sq.mono'
      ((W248_419359.continuous_g.comp continuous_norm).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hy := hle (EuclideanSpace.single 0 ‖x‖)
    have hr := hrad x (EuclideanSpace.single 0 ‖x‖) (by simp)
    rw [← hr] at hy
    have hu : W248_419359.u (EuclideanSpace.single 0 ‖x‖) = W248_419359.g ‖x‖ := by
      simp [W248_419359.u, W248_419359.k]
    rw [hu] at hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have e1 := sq_abs (W248_419359.g ‖x‖)
    have e2 := sq_abs (v x)
    nlinarith [abs_nonneg (W248_419359.g ‖x‖)]
  replace hint := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (f := fun r : ℝ => W248_419359.g r ^ 2)).1 hint
  simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hint
  have h1 : IntegrableOn (fun y : ℝ => y ^ (3 - 1) * W248_419359.g y ^ 2) (Set.Ioi 1) :=
    hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have h2 : IntegrableOn (fun _ : ℝ => (1 / 2 : ℝ)) (Set.Ioi 1) := by
    refine h1.mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 1 < y) => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hp := W248_419359.pos y
    unfold W248_419359.g
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    norm_num
    nlinarith [mul_le_mul (show 1 + y ^ 2 ≤ (1 + y) ^ 2 by nlinarith)
      (show 1 + y ^ 2 ≤ 2 * y ^ 2 by nlinarith) (by positivity) (by positivity)]
  rw [integrableOn_const_iff] at h2
  rcases h2 with h2 | h2
  · norm_num at h2
  · simp at h2
