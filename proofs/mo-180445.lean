import OMAStatements.S_mo_180445

open MeasureTheory Filter Set
open scoped BigOperators

lemma omaChirpPrefix {M : Type*} [AddCommMonoid M] {m n : ℕ} (hmn : m ≤ n)
    (f : ℕ → M) :
    (∑ k : Fin n, if k.val < m then f k.val else 0) = ∑ k : Fin m, f k.val := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < m then f k else 0),
    Fin.sum_univ_eq_sum_range f]
  calc
    _ = ∑ k ∈ Finset.range m, if k < m then f k else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono hmn)
      intro k _ hk
      exact if_neg (fun h => hk (Finset.mem_range.mpr h))
    _ = _ := Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.mp hk)

lemma omaChirpCore {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧
      ∀ u : ℝ, u ∈ Set.Icc 0 (1 / (6 * (m : ℝ)^2)) →
        Real.sqrt m / 2 ≤ ‖∑ k : Fin n, x k *
          Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I *
            (u : ℂ) * (k.val : ℂ) ^ (2 : ℕ))‖ := by
  let s := Real.sqrt (m : ℝ)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < s := Real.sqrt_pos.2 hmR
  have hs2 : s ^ 2 = (m : ℝ) := Real.sq_sqrt hmR.le
  let x : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 (fun k : Fin n => if k.val < m then (↑(s⁻¹) : ℂ) else 0)
  have hx (k : Fin n) : x k = if k.val < m then (↑(s⁻¹) : ℂ) else 0 := rfl
  refine ⟨x, ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq]
    simp only [hx, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le)]
    rw [omaChirpPrefix hmn (fun _ => s⁻¹ ^ 2)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hs2, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), Real.sqrt_one]
  · intro u hu
    have hcos (k : Fin m) : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * u * (k.val : ℝ)^2) := by
      have hk : (k.val : ℝ) ≤ m := by exact_mod_cast k.isLt.le
      have hku : u * (k.val : ℝ)^2 ≤ (1 / 6 : ℝ) := calc
        _ ≤ (1 / (6 * (m : ℝ)^2)) * (m : ℝ)^2 :=
          mul_le_mul hu.2 (pow_le_pow_left₀ (by positivity) hk 2) (by positivity) (by positivity)
        _ = _ := by field_simp
      rw [← Real.cos_pi_div_three]
      have hu0 := hu.1
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      calc
        _ = (2 * Real.pi) * (u * (k.val : ℝ)^2) := by ring
        _ ≤ (2 * Real.pi) * (1 / 6) := mul_le_mul_of_nonneg_left hku (by positivity)
        _ = _ := by ring
    let f (k : ℕ) : ℂ := (↑(s⁻¹) : ℂ) * Complex.exp
      ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (k : ℂ) ^ (2 : ℕ))
    have hf (k : Fin m) : (f k.val).re = s⁻¹ * Real.cos (2 * Real.pi * u * (k.val : ℝ)^2) := by
      have he : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (k.val : ℂ)^2 =
          Complex.ofReal (2 * Real.pi * u * (k.val : ℝ)^2) * Complex.I := by
        push_cast
        ring
      simp only [f, he, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hsum : (∑ k : Fin n, x k *
        Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (k.val : ℂ)^2)) =
        ∑ k : Fin m, f k.val := by
      rw [← omaChirpPrefix hmn f]
      apply Finset.sum_congr rfl
      intro k _
      rw [hx]
      split_ifs <;> simp [f]
    rw [hsum]
    calc
      _ = ∑ _ : Fin m, s⁻¹ * (1 / 2 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change s / 2 = (m : ℝ) * (s⁻¹ * (1 / 2))
        rw [← hs2]
        field_simp
      _ ≤ ∑ k : Fin m, (f k.val).re := by
        exact Finset.sum_le_sum (fun k _ => by rw [hf]; exact mul_le_mul_of_nonneg_left (hcos k) (by positivity))
      _ = (∑ k : Fin m, f k.val).re := by simp [Complex.re_sum]
      _ ≤ _ := Complex.re_le_norm _

lemma omaChirpPowSq {a : ℝ} (ha : 0 ≤ a) (e : ℝ) : (a ^ e) ^ 2 = a ^ (2 * e) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha]
  norm_num [mul_comm]

lemma omaChirpLog (r e : ℝ) (hr : 0 < r) (he : 0 < e) :
    ∀ᶠ y : ℝ in atTop, ‖Real.log y ^ r‖ ≤ (1 / 8 : ℝ) * ‖y ^ e‖ := by
  let d := e / (2 * r)
  let c := (1 / 8 : ℝ) ^ (1 / r)
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  filter_upwards [(tendsto_rpow_atTop hd).eventually_ge_atTop ((1 / d) / c),
    eventually_ge_atTop (1 : ℝ)] with y hy hy₁
  have hy₀ : 0 < y := by linarith
  have hlog₀ := Real.log_nonneg hy₁
  change (1 / d) / c ≤ y ^ d at hy
  have hcoef := (div_le_iff₀ hc).1 hy
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy₀ d)
  rw [Real.log_rpow hy₀] at hlog
  have hbase : Real.log y ≤ c * y ^ (e / r) := calc
    _ ≤ (y ^ d) / d := (le_div_iff₀ hd).2 (by linarith)
    _ = (1 / d) * y ^ d := by ring
    _ ≤ (y ^ d * c) * y ^ d := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = c * y ^ (e / r) := by
      rw [mul_comm (y ^ d) c, mul_assoc, ← Real.rpow_add hy₀,
        show d + d = e / r by dsimp [d]; ring]
  have hh := Real.rpow_le_rpow hlog₀ hbase hr.le
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hy₀.le _),
    ← Real.rpow_mul hy₀.le, div_mul_cancel₀ _ hr.ne'] at hh
  have hcr : c ^ r = (1 / 8 : ℝ) := by
    dsimp [c]
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (1 / 8 : ℝ)), one_div_mul_cancel hr.ne', Real.rpow_one]
  rw [hcr] at hh
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlog₀ _),
    Real.norm_of_nonneg (Real.rpow_nonneg hy₀.le _)] using hh

lemma omaChirpScale (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (N : ℕ) :
    ∃ m n : ℕ, 0 < m ∧ m ≤ n ∧ N < n ∧
      1 / (6 * (m : ℝ)^2) ≤ 1 ∧
      Real.rpow (Real.log (n : ℝ)) α ≤ Real.sqrt m / 2 ∧
      1 / Real.rpow (n : ℝ) β < 1 / (6 * (m : ℝ)^2) := by
  let e := min (1 / 2 : ℝ) (β / 4)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he₁ : e ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have heβ : 0 < β - 2 * e := by linarith [show e ≤ β / 4 from min_le_right _ _]
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlarge := (tendsto_rpow_atTop he).comp ht |>.eventually_ge_atTop 2
  have hpower := (tendsto_rpow_atTop heβ).comp ht |>.eventually_gt_atTop 6
  have hlogs := ht.eventually (omaChirpLog (2 * α) e (by positivity) he)
  have hev : ∀ᶠ n : ℕ in atTop, N < n ∧ 2 ≤ (n : ℝ) ^ e ∧
      6 < (n : ℝ) ^ (β - 2 * e) ∧
      ‖Real.log (n : ℝ) ^ (2 * α)‖ ≤ (1 / 8 : ℝ) * ‖(n : ℝ) ^ e‖ := by
    filter_upwards [eventually_gt_atTop N, hlarge, hpower, hlogs] with n hN h₁ h₂ h₃
    exact ⟨hN, h₁, h₂, h₃⟩
  obtain ⟨n, hn, hlarge, hpower, hlogs⟩ := hev.exists
  let t := (n : ℝ) ^ e
  let m := Nat.floor t
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (0 : ℝ) < n := by linarith
  have ht₀ : 0 ≤ t := by positivity
  have hmt : (m : ℝ) ≤ t := Nat.floor_le ht₀
  have ht₂ : t ≤ 2 * (m : ℝ) := by
    have h := Nat.lt_floor_add_one t
    change t < (m : ℝ) + 1 at h
    change 2 ≤ t at hlarge
    linarith
  have hm : 0 < m := Nat.floor_pos.2 (by change 2 ≤ t at hlarge; linarith)
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmn : m ≤ n := by
    have h := (Real.rpow_le_rpow_of_exponent_le hn₁ he₁)
    rw [Real.rpow_one] at h
    exact_mod_cast hmt.trans h
  have hlog₀ : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn₁
  have hlogpow₀ : 0 ≤ Real.log (n : ℝ) ^ α := Real.rpow_nonneg hlog₀ _
  refine ⟨m, n, hm, hmn, hn, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith [sq_nonneg ((m : ℝ) - 1)]
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog₀ _), Real.norm_of_nonneg ht₀,
      ← omaChirpPowSq hlog₀ α] at hlogs
    have h : (2 * Real.log (n : ℝ) ^ α)^2 ≤ (m : ℝ) := by linarith
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [mul_comm]
    exact (Real.le_sqrt (by positivity) (by positivity)).2 h
  · apply one_div_lt_one_div_of_lt (by positivity)
    calc
      _ ≤ 6 * t ^ 2 := by gcongr
      _ < (n : ℝ) ^ (β - 2 * e) * t ^ 2 :=
        mul_lt_mul_of_pos_right hpower (by dsimp [t]; positivity)
      _ = (n : ℝ) ^ β := by
        rw [show t ^ 2 = (n : ℝ) ^ (2 * e) from omaChirpPowSq hn₀.le e,
          ← Real.rpow_add hn₀]
        congr 1
        ring

theorem OMA.solution : type_of% @OMA.S_mo_180445.main := by
  intro α β hα hβ N
  obtain ⟨m, n, hm, hmn, hn, hδ, hlog, hprob⟩ := omaChirpScale α β hα hβ N
  obtain ⟨x, hx, hcore⟩ := omaChirpCore hm hmn
  refine ⟨n, hn, x, hx, ?_⟩
  let J := Set.Icc (0 : ℝ) (1 / (6 * (m : ℝ)^2))
  have hJ : J ⊆ Set.Icc (0 : ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans hδ⟩
  have hv : ((volume : Measure ℝ).restrict (Set.Icc 0 1)) J =
      ENNReal.ofReal (1 / (6 * (m : ℝ)^2)) := by
    rw [Measure.restrict_apply (show MeasurableSet J from measurableSet_Icc),
      Set.inter_eq_left.mpr hJ]
    simp [J, Real.volume_Icc]
  refine lt_of_lt_of_le ?_ (measure_mono (s := J) ?_)
  · rw [hv]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hprob
  · exact fun u hu => hlog.trans (hcore u hu)
