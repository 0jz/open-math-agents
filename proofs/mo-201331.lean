import OMAStatements.S_mo_201331

open MeasureTheory Filter Set
open scoped Topology BigOperators
open OMA.S_mo_201331

namespace OMA

abbrev Plane := Ambient 1
abbrev TF := TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ (⊤ : ENat)

noncomputable def bump : ContDiffBump (0 : Plane) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def dil (r : ℝ) : Plane →L[ℝ] Plane := r⁻¹ • ContinuousLinearMap.id ℝ Plane

noncomputable def cut (r : ℝ) : Plane → ℝ := fun x => bump (dil r x)

theorem cut_smooth (r : ℝ) : ContDiff ℝ (↑(⊤ : ENat)) (cut r) :=
  bump.contDiff.comp (dil r).contDiff

theorem cut_deriv (r : ℝ) (x : Plane) :
    fderiv ℝ (cut r) x = r⁻¹ • fderiv ℝ (bump : Plane → ℝ) (dil r x) := by
  have hb : ContDiff ℝ (↑(⊤ : ENat)) (bump : Plane → ℝ) := bump.contDiff
  have hd := hb.differentiable (by simp)
  change fderiv ℝ ((bump : Plane → ℝ) ∘ dil r) x = _
  rw [fderiv_comp x (hd _) (dil r).differentiableAt, (dil r).fderiv]
  simp [dil]

theorem norm_dil {r : ℝ} (hr : 0 < r) (x : Plane) : ‖dil r x‖ = r⁻¹ * ‖x‖ := by
  simp [dil, norm_smul, Real.norm_of_nonneg hr.le]

theorem cut_one {r : ℝ} (hr : 0 < r) {x : Plane} (hx : ‖x‖ ≤ r) : cut r x = 1 := by
  apply bump.one_of_mem_closedBall
  change dist (dil r x) 0 ≤ 1
  rw [dist_zero_right, norm_dil hr, inv_mul_le_iff₀ hr, mul_one]
  exact hx

theorem cut_zero {r : ℝ} (hr : 0 < r) {x : Plane} (hx : 2 * r ≤ ‖x‖) : cut r x = 0 := by
  apply bump.zero_of_le_dist
  change 2 ≤ dist (dil r x) 0
  rw [dist_zero_right, norm_dil hr, le_inv_mul_iff₀ hr]
  simpa [mul_comm] using hx

theorem cut_deriv_zero_small {r : ℝ} (hr : 0 < r) {x : Plane} (hx : ‖x‖ < r) :
    fderiv ℝ (cut r) x = 0 := by
  have h : cut r =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with z (hz : ‖z‖ < r)
    exact cut_one hr hz.le
  rw [h.fderiv_eq]
  simp

theorem cut_deriv_zero_large {r : ℝ} (hr : 0 < r) {x : Plane} (hx : 2 * r < ‖x‖) :
    fderiv ℝ (cut r) x = 0 := by
  have h : cut r =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z (hz : 2 * r < ‖z‖)
    exact cut_zero hr hz.le
  rw [h.fderiv_eq]
  simp

theorem cut_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (cut r) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (2*r))
  intro x hx
  apply cut_zero hr
  exact (not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hx : ¬ ‖x‖ ≤ 2*r)).le

theorem smooth_int {f : Plane → ℝ} (hs : ContDiff ℝ (↑(⊤ : ENat)) f) (hc : HasCompactSupport f) (μ : Measure Plane) [IsLocallyFiniteMeasure μ] :
    Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ := by
  apply ((hs.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
  have h := (hc.fderiv ℝ).norm
  simpa only [pow_two, ← Pi.mul_def] using h.mul_right (f' := fun x => ‖fderiv ℝ f x‖)

noncomputable def cost : ℝ := ∫ x : Plane, ‖fderiv ℝ (bump : Plane → ℝ) x‖ ^ 2

theorem cost_nonneg : 0 ≤ cost := integral_nonneg fun _ => sq_nonneg _

theorem cut_cost {r : ℝ} (hr : 0 < r) : (∫ x, ‖fderiv ℝ (cut r) x‖ ^ 2) = cost := by
  simp_rw [cut_deriv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow]
  rw [integral_const_mul]
  have hd : Module.finrank ℝ Plane = 2 := by simp [Plane, Ambient]
  have hi := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane)
    (fun z : Plane => ‖fderiv ℝ (bump : Plane → ℝ) z‖ ^ 2) hr.le
  rw [hd, smul_eq_mul] at hi
  change r⁻¹ ^ 2 * (∫ x : Plane, (fun z : Plane => ‖fderiv ℝ (bump : Plane → ℝ) z‖ ^ 2) (r⁻¹ • x)) = cost
  rw [hi]
  unfold cost
  field_simp

noncomputable def shell (i : ℕ) : Plane → ℝ := cut (3 ^ i)

theorem shell_diff (i : ℕ) : Differentiable ℝ (shell i) := (cut_smooth _).differentiable (by simp)

theorem shell_disjoint (x : Plane) {i j : ℕ} (h : i < j) :
    fderiv ℝ (shell i) x = 0 ∨ fderiv ℝ (shell j) x = 0 := by
  by_cases hx : 2 * (3:ℝ)^i < ‖x‖
  · exact Or.inl (cut_deriv_zero_large (by positivity) hx)
  · right
    apply cut_deriv_zero_small (by positivity)
    have hp : (3:ℝ)^(i+1) ≤ 3^j := pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ] at hp
    have hi : 0 < (3:ℝ)^i := by positivity
    linarith

theorem sq_sum_sparse {V : Type*} [SeminormedAddCommGroup V] (v : ℕ → V)
    (h : ∀ i j, i < j → v i = 0 ∨ v j = 0) (s : Finset ℕ) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    by_cases hv : v a = 0
    · simpa [hv] using ih
    · have hz : ∀ i ∈ s, v i = 0 := by
        intro i hi
        rcases lt_trichotomy i a with hl | he | hg
        · exact (h i a hl).resolve_right hv
        · exact (ha (he ▸ hi)).elim
        · exact (h a i hg).resolve_left hv
      rw [Finset.sum_eq_zero hz, add_zero]
      rw [Finset.sum_eq_zero (fun i hi => by simp [hz i hi]), add_zero]

noncomputable def sumShell (n : ℕ) : Plane → ℝ := fun x => ∑ i ∈ Finset.range (n+1), shell i x

theorem sum_smooth (n : ℕ) : ContDiff ℝ (↑(⊤ : ENat)) (sumShell n) := by
  induction n with
  | zero =>
    have h : sumShell 0 = shell 0 := by funext x; simp [sumShell]
    rw [h]
    exact cut_smooth _
  | succ n ih =>
    have h : sumShell (n+1) = sumShell n + shell (n+1) := by
      funext x
      exact Finset.sum_range_succ (fun i => shell i x) (n+1)
    rw [h]
    exact ih.add (cut_smooth _)

theorem sum_compact (n : ℕ) : HasCompactSupport (sumShell n) := by
  have he : (∑ i ∈ Finset.range (n+1), shell i) = sumShell n := by
    funext x
    simp [sumShell, Finset.sum_apply]
  rw [← he]
  exact HasCompactSupport.finset_sum fun i _ => cut_compact (by positivity)

theorem sum_cost (n : ℕ) : (∫ x, ‖fderiv ℝ (sumShell n) x‖ ^ 2) = ((n:ℝ)+1) * cost := by
  have h (x : Plane) : ‖fderiv ℝ (sumShell n) x‖ ^ 2 = ∑ i ∈ Finset.range (n+1), ‖fderiv ℝ (shell i) x‖ ^ 2 := by
    unfold sumShell
    rw [fderiv_fun_sum (fun i _ => shell_diff i x)]
    exact sq_sum_sparse _ (fun _ _ hlt => shell_disjoint x hlt) _
  simp_rw [h]
  have hi (i : ℕ) : Integrable (fun x => ‖fderiv ℝ (shell i) x‖ ^ 2) volume :=
    smooth_int (cut_smooth _) (cut_compact (by positivity : 0 < (3:ℝ)^i)) volume
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have he (i : ℕ) : (∫ x, ‖fderiv ℝ (shell i) x‖ ^ 2) = cost := cut_cost (by positivity : 0 < (3:ℝ)^i)
  simp [he, nsmul_eq_mul, Nat.cast_add]

noncomputable def avg (n : ℕ) : Plane → ℝ := fun x => ((n:ℝ)+1)⁻¹ * sumShell n x

theorem avg_smooth (n : ℕ) : ContDiff ℝ (↑(⊤ : ENat)) (avg n) :=
  contDiff_const.mul (sum_smooth n)

theorem avg_compact (n : ℕ) : HasCompactSupport (avg n) := (sum_compact n).mul_left

theorem avg_cost (n : ℕ) : (∫ x, ‖fderiv ℝ (avg n) x‖ ^ 2) = cost / ((n:ℝ)+1) := by
  unfold avg
  simp_rw [fderiv_const_mul ((sum_smooth n).differentiable (by simp) _),
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)⁻¹), mul_pow]
  rw [integral_const_mul, sum_cost]
  have hn : 0 < (n:ℝ)+1 := by positivity
  field_simp

theorem avg_one (n : ℕ) {x : Plane} (hx : ‖x‖ ≤ 1) : avg n x = 1 := by
  have h (i : ℕ) : shell i x = 1 := cut_one (by positivity) (hx.trans (one_le_pow₀ (by norm_num)))
  simp only [avg, sumShell, h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one]
  exact inv_mul_cancel₀ (by positivity)

noncomputable def seq (n : ℕ) : TF :=
  if n % 2 = 0 then 0 else ⟨avg n, avg_smooth n, avg_compact n, by simp⟩

theorem seq_cost_le (n : ℕ) : (∫ x, ‖fderiv ℝ (seq n : Plane → ℝ) x‖ ^ 2) ≤ cost / ((n:ℝ)+1) := by
  unfold seq
  split
  · simpa using div_nonneg cost_nonneg (by positivity : 0 ≤ (n:ℝ)+1)
  · exact (avg_cost n).le

theorem norm_grad (f : Plane → ℝ) (x : Plane) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  calc
    _ = ‖InnerProductSpace.toDual ℝ Plane (gradient f x)‖ :=
      ((InnerProductSpace.toDual ℝ Plane).norm_map _).symm
    _ = _ := congrArg norm toDual_gradient

theorem weight_one : weightedVolume 1 1 = halfVolume 1 := by
  simp [weightedVolume]

theorem sq_norm_sub_le {V : Type*} [SeminormedAddCommGroup V] (v w : V) :
    ‖v - w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h := norm_sub_le v w
  calc
    ‖v - w‖ ^ 2 ≤ (‖v‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h _
    _ ≤ _ := by nlinarith [sq_nonneg (‖v‖ - ‖w‖)]

theorem seq_diff_cost (m n : ℕ) :
    (∫ x, ‖fderiv ℝ (fun z => seq m z - seq n z) x‖ ^ 2 ∂(halfVolume 1)) ≤
      2 * (cost / ((m:ℝ)+1)) + 2 * (cost / ((n:ℝ)+1)) := by
  let f : Plane → ℝ := seq m
  let g : Plane → ℝ := seq n
  have hf : ContDiff ℝ (↑(⊤ : ENat)) f := (seq m).contDiff
  have hg : ContDiff ℝ (↑(⊤ : ENat)) g := (seq n).contDiff
  have hfc : HasCompactSupport f := (seq m).hasCompactSupport
  have hgc : HasCompactSupport g := (seq n).hasCompactSupport
  have hfi := smooth_int hf hfc volume
  have hgi := smooth_int hg hgc volume
  change (∫ x, ‖fderiv ℝ (f - g) x‖ ^ 2 ∂(halfVolume 1)) ≤ _
  calc
    _ ≤ ∫ x, ‖fderiv ℝ (f - g) x‖ ^ 2 ∂(volume : Measure Plane) :=
      integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => sq_nonneg _)
        (smooth_int (hf.sub hg) (hfc.sub hgc) volume)
    _ ≤ ∫ x, (2 * ‖fderiv ℝ f x‖ ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2) ∂(volume : Measure Plane) := by
      apply integral_mono (smooth_int (hf.sub hg) (hfc.sub hgc) volume)
        ((hfi.const_mul 2).add (hgi.const_mul 2))
      intro x
      change ‖fderiv ℝ (f - g) x‖ ^ 2 ≤ _
      rw [fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
      exact sq_norm_sub_le _ _
    _ = 2 * (∫ x, ‖fderiv ℝ f x‖ ^ 2) + 2 * (∫ x, ‖fderiv ℝ g x‖ ^ 2) := by
      rw [integral_add (hfi.const_mul 2) (hgi.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ _ := by linarith [seq_cost_le m, seq_cost_le n]

theorem seq_cauchy (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, ∀ m n : ℕ, k ≤ m → k ≤ n →
    energyNorm (N := 1) 1 (fun z => seq m z - seq n z) < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * cost / ε^2)
  refine ⟨k, fun m n hm hn => ?_⟩
  have hk' : 4 * cost < (k:ℝ) * ε^2 := (div_lt_iff₀ (by positivity)).mp hk
  have hb (a : ℕ) (ha : k ≤ a) : cost / ((a:ℝ)+1) < ε^2 / 4 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have hka : (k:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
    have hh := mul_le_mul_of_nonneg_right hka (sq_nonneg ε)
    nlinarith [sq_pos_of_pos hε]
  rw [energyNorm, weight_one]
  simp_rw [norm_grad]
  apply (Real.sqrt_lt' hε).mpr
  linarith [seq_diff_cost m n, hb m hm, hb n hn]

theorem seq_no_limit {x : Plane} (hx : ‖x‖ ≤ 1) (a : ℝ) :
    ¬ Tendsto (fun n => seq n x) atTop (nhds a) := by
  intro h
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp h (1/3) (by norm_num)
  have h0 := hk (2*k) (by omega)
  have h1 := hk (2*k+1) (by omega)
  have hm0 : (2*k)%2 = 0 := by omega
  have hm1 : (2*k+1)%2 ≠ 0 := by omega
  simp only [seq, if_pos hm0, if_neg hm1] at h0 h1
  change dist (0:ℝ) a < 1/3 at h0
  change dist (avg (2*k+1) x) a < 1/3 at h1
  rw [avg_one _ hx] at h1
  rw [Real.dist_eq, abs_lt] at h0 h1
  linarith

theorem seq_not_ae (φ : Plane → ℝ) :
    ¬ (∀ᵐ x ∂(halfVolume 1), Tendsto (fun n => seq n x) atTop (nhds (φ x))) := by
  intro h
  let S := Metric.ball (0 : Plane) 1 ∩ halfSpace 1
  have hop : IsOpen S := Metric.isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last 1)).continuous)
  have hne : S.Nonempty := by
    refine ⟨EuclideanSpace.single (Fin.last 1) (1/2 : ℝ), ?_, ?_⟩
    · norm_num [Metric.mem_ball, dist_zero_right]
    · change 0 < (EuclideanSpace.single (Fin.last 1) (1/2 : ℝ)) (Fin.last 1)
      norm_num
  have hμ : (ae ((volume : Measure Plane).restrict S)).NeBot :=
    ae_restrict_neBot.mpr (hop.measure_ne_zero volume hne)
  have h' : ∀ᵐ x ∂((volume : Measure Plane).restrict S), Tendsto (fun n => seq n x) atTop (nhds (φ x)) :=
    h.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))
  have ha : ∀ᵐ x ∂((volume : Measure Plane).restrict S), False := by
    filter_upwards [h', self_mem_ae_restrict hop.measurableSet] with x hlim hx
    exact seq_no_limit ((by simpa [Metric.mem_ball, dist_zero_right] using hx.1 : ‖x‖ < 1).le) _ hlim
  exact ha.exists.elim fun _ hf => hf

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201331.main) := by
  intro h
  obtain ⟨φ, hφ, _⟩ := h 1 (by norm_num) 1 (by norm_num) (by norm_num) OMA.seq OMA.seq_cauchy
  exact OMA.seq_not_ae φ hφ