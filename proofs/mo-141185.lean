import OMAStatements.S_mo_141185
import Mathlib

namespace OMA.W214

open OMA.S_mo_141185

theorem li2_hasDeriv (z : ℝ) (hz : |z| < 1) :
    HasDerivAt Li2 (∑' k : ℕ, z ^ k / ((k : ℝ) + 1)) z := by
  obtain ⟨r, hr1, hr2⟩ := exists_between hz
  have hr0 : 0 ≤ r := (abs_nonneg z).trans hr1.le
  have hu : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr2
  have hz' : z ∈ Set.Ioo (-r) r := abs_lt.mp hr1
  have h0 : (0 : ℝ) ∈ Set.Ioo (-r) r := by
    constructor <;> linarith [abs_nonneg z]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun (k : ℕ) (y : ℝ) => y ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
    (g' := fun (k : ℕ) (y : ℝ) => y ^ k / ((k : ℝ) + 1)) hu isOpen_Ioo isPreconnected_Ioo
    ?_ ?_ h0 ?_ hz'
  · intro n y _
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have := (hasDerivAt_pow (n + 1) y).div_const (((n : ℝ) + 1) ^ 2)
    refine this.congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  · intro n y hy
    have hy' : |y| ≤ r := (abs_lt.mpr hy).le
    rw [Real.norm_eq_abs, abs_div, abs_pow]
    have h1 : |y| ^ n ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg y) hy' n
    have h2 : (1 : ℝ) ≤ |(n : ℝ) + 1| := by
      rw [abs_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    calc |y| ^ n / |(n : ℝ) + 1| ≤ |y| ^ n / 1 :=
          div_le_div_of_nonneg_left (by positivity) one_pos h2
      _ = |y| ^ n := div_one _
      _ ≤ r ^ n := h1
  · simp

theorem li2_hasDeriv' (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt Li2 (-Real.log (1 - z) / z) z := by
  have hz : |z| < 1 := by rw [abs_of_pos hz0]; exact hz1
  have h := li2_hasDeriv z hz
  have h2 := (Real.hasSum_pow_div_log_of_abs_lt_one hz).tsum_eq
  have h3 : (∑' k : ℕ, z ^ k / ((k : ℝ) + 1)) = -Real.log (1 - z) / z := by
    rw [← h2, eq_div_iff hz0.ne', ← tsum_mul_right]
    congr 1
    ext k
    ring
  rw [h3] at h
  exact h

noncomputable def F (u : ℝ) : ℝ :=
  Li2 ((2 * u - 1) ^ 2) - 4 * Li2 (2 * u - 1) + 4 * Li2 ((2 * u - 1) / u)
    - Li2 ((2 * u - 1) / u ^ 2)

theorem F_deriv (u : ℝ) (h1 : 1 / 2 < u) (h2 : u < 1) : HasDerivAt F 0 u := by
  have hu0 : 0 < u := by linarith
  have hA : 0 < 2 * u - 1 := by linarith
  have hA1 : 2 * u - 1 < 1 := by linarith
  have hB0 : 0 < (2 * u - 1) / u := div_pos hA hu0
  have hB1 : (2 * u - 1) / u < 1 := by rw [div_lt_one hu0]; linarith
  have hC0 : 0 < (2 * u - 1) / u ^ 2 := div_pos hA (by positivity)
  have hC1 : (2 * u - 1) / u ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg (u - 1)]
  have hS0 : 0 < (2 * u - 1) ^ 2 := by positivity
  have hS1 : (2 * u - 1) ^ 2 < 1 := by nlinarith
  have g2 : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul 2).sub_const 1
  have g1 : HasDerivAt (fun u : ℝ => (2 * u - 1) ^ 2) (2 * (2 * u - 1) * 2) u := by
    have h := g2.pow 2
    exact h.congr_deriv (by norm_num)
  have g3 : HasDerivAt (fun u : ℝ => (2 * u - 1) / u) ((2 * u - (2 * u - 1) * 1) / u ^ 2) u :=
    g2.div (hasDerivAt_id u) hu0.ne'
  have gsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have g4 : HasDerivAt (fun u : ℝ => (2 * u - 1) / u ^ 2)
      ((2 * u ^ 2 - (2 * u - 1) * (2 * u)) / (u ^ 2) ^ 2) u :=
    g2.div gsq (by positivity)
  have k1 := HasDerivAt.comp (h₂ := Li2) (h := fun u : ℝ => (2 * u - 1) ^ 2) u (li2_hasDeriv' _ hS0 hS1) g1
  have k2 := HasDerivAt.comp (h₂ := Li2) (h := fun u : ℝ => 2 * u - 1) u (li2_hasDeriv' _ hA hA1) g2
  have k3 := HasDerivAt.comp (h₂ := Li2) (h := fun u : ℝ => (2 * u - 1) / u) u (li2_hasDeriv' _ hB0 hB1) g3
  have k4 := HasDerivAt.comp (h₂ := Li2) (h := fun u : ℝ => (2 * u - 1) / u ^ 2) u (li2_hasDeriv' _ hC0 hC1) g4
  have key := ((k1.sub (k2.const_mul 4)).add (k3.const_mul 4)).sub k4
  have l1 : Real.log (1 - (2 * u - 1) ^ 2) = 2 * Real.log 2 + Real.log u + Real.log (1 - u) := by
    have : 1 - (2 * u - 1) ^ 2 = 2 * 2 * u * (1 - u) := by ring
    rw [this, Real.log_mul (by positivity) (by linarith), Real.log_mul (by positivity) hu0.ne',
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have l2 : Real.log (1 - (2 * u - 1)) = Real.log 2 + Real.log (1 - u) := by
    have : 1 - (2 * u - 1) = 2 * (1 - u) := by ring
    rw [this, Real.log_mul (by norm_num) (by linarith)]
  have l3 : Real.log (1 - (2 * u - 1) / u) = Real.log (1 - u) - Real.log u := by
    have : 1 - (2 * u - 1) / u = (1 - u) / u := by field_simp; ring
    rw [this, Real.log_div (by linarith) hu0.ne']
  have l4 : Real.log (1 - (2 * u - 1) / u ^ 2) = 2 * Real.log (1 - u) - 2 * Real.log u := by
    have : 1 - (2 * u - 1) / u ^ 2 = ((1 - u) / u) ^ 2 := by field_simp; ring
    rw [this, Real.log_pow, Real.log_div (by linarith) hu0.ne']
    push_cast
    ring
  have hval : (0 : ℝ) = -Real.log (1 - (2 * u - 1) ^ 2) / (2 * u - 1) ^ 2 * (2 * (2 * u - 1) * 2) -
      4 * (-Real.log (1 - (2 * u - 1)) / (2 * u - 1) * 2) +
      4 * (-Real.log (1 - (2 * u - 1) / u) / ((2 * u - 1) / u) * ((2 * u - (2 * u - 1) * 1) / u ^ 2)) -
      -Real.log (1 - (2 * u - 1) / u ^ 2) / ((2 * u - 1) / u ^ 2) *
        ((2 * u ^ 2 - (2 * u - 1) * (2 * u)) / (u ^ 2) ^ 2) := by
    rw [l1, l2, l3, l4]
    have hA' := hA.ne'
    have hu' := hu0.ne'
    field_simp
    ring
  rw [hval]
  exact key

theorem F_half : F (1 / 2) = 0 := by
  unfold F
  norm_num

theorem F_cont : ContinuousAt F (1 / 2) := by
  have hc : ∀ z : ℝ, |z| < 1 → ContinuousAt Li2 z := fun z hz => (li2_hasDeriv z hz).continuousAt
  have c2 : ContinuousAt (fun u : ℝ => 2 * u - 1) (1 / 2) := by fun_prop
  have c1 : ContinuousAt (fun u : ℝ => (2 * u - 1) ^ 2) (1 / 2) := by fun_prop
  have c3 : ContinuousAt (fun u : ℝ => (2 * u - 1) / u) (1 / 2) :=
    c2.div continuousAt_id (by norm_num)
  have c4 : ContinuousAt (fun u : ℝ => (2 * u - 1) / u ^ 2) (1 / 2) :=
    c2.div (by fun_prop) (by norm_num)
  have d1 : ContinuousAt (fun u : ℝ => Li2 ((2 * u - 1) ^ 2)) (1 / 2) :=
    ContinuousAt.comp (g := Li2) (hc _ (by norm_num)) c1
  have d2 : ContinuousAt (fun u : ℝ => Li2 (2 * u - 1)) (1 / 2) :=
    ContinuousAt.comp (g := Li2) (hc _ (by norm_num)) c2
  have d3 : ContinuousAt (fun u : ℝ => Li2 ((2 * u - 1) / u)) (1 / 2) :=
    ContinuousAt.comp (g := Li2) (hc _ (by norm_num)) c3
  have d4 : ContinuousAt (fun u : ℝ => Li2 ((2 * u - 1) / u ^ 2)) (1 / 2) :=
    ContinuousAt.comp (g := Li2) (hc _ (by norm_num)) c4
  exact ((d1.sub (continuousAt_const.mul d2)).add (continuousAt_const.mul d3)).sub d4

open Filter Topology in
theorem F_zero (u : ℝ) (h1 : 1 / 2 < u) (h2 : u < 1) : F u = 0 := by
  have hconst : ∀ y ∈ Set.Ioo (1 / 2 : ℝ) 1, F y = F u := by
    intro y hy
    refine isOpen_Ioo.is_const_of_deriv_eq_zero (s := Set.Ioo (1 / 2 : ℝ) 1) isPreconnected_Ioo
      ?_ ?_ hy ⟨h1, h2⟩
    · intro w hw
      exact (F_deriv w hw.1 hw.2).differentiableAt.differentiableWithinAt
    · intro w hw
      exact (F_deriv w hw.1 hw.2).deriv
  have t1 : Tendsto F (𝓝[>] (1 / 2 : ℝ)) (𝓝 (F (1 / 2))) :=
    F_cont.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto F (𝓝[>] (1 / 2 : ℝ)) (𝓝 (F u)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)] with y hy
    exact (hconst y hy).symm
  have := tendsto_nhds_unique t2 t1
  rw [this, F_half]

end OMA.W214

open OMA.S_mo_141185 in
theorem OMA.solution : type_of% @OMA.S_mo_141185.main := by
  intro n hn x hx1 hx2 hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hx0 : 0 < x := by linarith
  have hu1 : 1 / 2 < 1 / x := by
    rw [lt_div_iff₀ hx0]; linarith
  have hu2 : 1 / x < 1 := by
    rw [div_lt_one hx0]; exact hx1
  have hF := OMA.W214.F_zero (1 / x) hu1 hu2
  unfold OMA.W214.F at hF
  have hp : x ^ m ≠ 0 := by positivity
  have hx' : x ≠ 0 := hx0.ne'
  have e0 : x ^ m * x * (2 - x) = 1 := by rw [← hx]; ring
  have e2 : 1 / x ^ (m + 1 + 1) = 2 * (1 / x) - 1 := by
    field_simp
    linear_combination (-x) * e0
  have e1 : 1 / x ^ (2 * (m + 1) + 2) = (2 * (1 / x) - 1) ^ 2 := by
    rw [← e2]; field_simp; ring
  have e3 : 1 / x ^ (m + 1) = (2 * (1 / x) - 1) / (1 / x) := by
    field_simp
    linear_combination (-1 : ℝ) * e0
  have e4 : 1 / x ^ (m + 1 - 1) = (2 * (1 / x) - 1) / (1 / x) ^ 2 := by
    rw [Nat.add_sub_cancel]
    field_simp
    linear_combination (-1 : ℝ) * e0
  rw [e1, e2, e3, e4]
  exact hF
