import OMAStatements.S_mo_62582

open Filter OMA.S_mo_62582
open scoped Topology

namespace OMA62582

noncomputable def A (z : ℝ) := Real.sqrt 2 + z
noncomputable def B (z : ℝ) := Real.sqrt 2 + z ^ 3
noncomputable def D (k z : ℝ) := A z / (k * B z)
noncomputable def C (k z : ℝ) := 1 / (k + 1) + D k z

lemma forms {k : ℝ} (hk : 1 < k) :
    radius k - k = u k ^ 2 * D k (u k / v k) ∧
    value k = A (u k / v k) / u k / (radius k - k) := by
  have hu : 0 < u k := Real.sqrt_pos.2 (by nlinarith)
  have hv : 0 < v k := Real.sqrt_pos.2 (by nlinarith)
  have hk' : 0 < k := by linarith
  have hs : 0 < Real.sqrt 2 := by positivity
  constructor
  · unfold radius D A B
    field_simp <;> ring
  · unfold value A
    rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
    change (Real.sqrt 2 / u k + 1 / v k) / _ = _
    field_simp <;> ring

noncomputable def near (k : ℝ) :=
  let z := u k / v k
  A z * C k z * Real.sqrt (C k z) / D k z

noncomputable def U (t : ℝ) := Real.sqrt (1 - t ^ 2)
noncomputable def V (t : ℝ) := Real.sqrt (2 - t ^ 2)
noncomputable def far (t : ℝ) :=
  let z := U t / V t
  B z / U t ^ 3 * (1 + U t ^ 2 * (A z / B z)) ^ 2

lemma near_eq {k : ℝ} (hk : 1 < k) :
    value k * (radius k - 1) * Real.sqrt (radius k - 1) = near k := by
  let z := u k / v k
  have hu : 0 < u k := Real.sqrt_pos.2 (by nlinarith)
  have hv : 0 < v k := Real.sqrt_pos.2 (by nlinarith)
  have hz : 0 < z := div_pos hu hv
  have hd : 0 < D k z := by unfold D A B; positivity
  have hu2 : u k ^ 2 = k ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  obtain ⟨hR, hf⟩ := forms hk
  change radius k - k = u k ^ 2 * D k z at hR
  have he : radius k - 1 = u k ^ 2 * C k z := by
    unfold C
    have hn : k + 1 ≠ 0 := by linarith
    rw [mul_add]
    have h : u k ^ 2 * (1 / (k + 1)) = k - 1 := by
      rw [hu2]; field_simp; ring
    linarith
  rw [hf, he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu.le, hR]
  change A z / u k / (u k ^ 2 * D k z) * (u k ^ 2 * C k z) *
      (u k * Real.sqrt (C k z)) = A z * C k z * Real.sqrt (C k z) / D k z
  field_simp

lemma far_eq {k : ℝ} (hk : 1 < k) :
    value k * radius k ^ 2 = far k⁻¹ := by
  have hk' : 0 < k := by linarith
  have hu : 0 < u k := Real.sqrt_pos.2 (by nlinarith)
  have hv : 0 < v k := Real.sqrt_pos.2 (by nlinarith)
  have hU : U k⁻¹ = u k / k := by
    unfold U u
    rw [show 1 - k⁻¹ ^ 2 = (k^2-1)/k^2 by field_simp, Real.sqrt_div (by nlinarith), Real.sqrt_sq hk'.le]
  have hV : V k⁻¹ = v k / k := by
    unfold V v
    rw [show 2 - k⁻¹ ^ 2 = (2*k^2-1)/k^2 by field_simp, Real.sqrt_div (by nlinarith), Real.sqrt_sq hk'.le]
  let z := u k / v k
  have hz : 0 < z := div_pos hu hv
  have ha : 0 < A z := by unfold A; positivity
  have hb : 0 < B z := by unfold B; positivity
  obtain ⟨hR, hf⟩ := forms hk
  change radius k - k = u k ^ 2 * D k z at hR
  rw [hf, hR]
  have hrad : radius k = k + u k ^ 2 * D k z := by linarith
  rw [hrad]
  unfold far
  simp only [hU, hV]
  rw [show u k / k / (v k / k) = z by dsimp [z]; field_simp]
  change A z / u k / (u k ^ 2 * D k z) * (k + u k ^ 2 * D k z)^2 = _
  unfold D
  field_simp <;> ring

lemma cn : ContinuousAt near 1 := by
  unfold near C D A B u v
  fun_prop (disch := norm_num <;> positivity)

lemma cf : ContinuousAt far 0 := by
  unfold far U V A B
  fun_prop (disch := norm_num <;> positivity)

lemma nv : near 1 = Real.sqrt 2 * (3 / 2) * Real.sqrt (3 / 2) := by
  norm_num [near, C, D, A, B, u, v]

lemma fv : far 0 = 121 / (10 * Real.sqrt 2) := by
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hp : 0 < Real.sqrt 2 := by positivity
  norm_num [far, U, V, A, B]
  field_simp
  norm_num [show Real.sqrt 2 ^ 4 = 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs]; norm_num, hs]

end OMA62582

open OMA62582

theorem OMA.solution : type_of% @OMA.S_mo_62582.main := by
  constructor
  · rw [← nv]
    apply (cn.continuousWithinAt.tendsto).congr'
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact (near_eq hk).symm
  · rw [← fv]
    apply (cf.tendsto.comp (tendsto_inv_atTop_zero : Tendsto (fun k : ℝ => k⁻¹) atTop (𝓝 0))).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with k hk
    exact (far_eq hk).symm
