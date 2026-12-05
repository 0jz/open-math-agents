import OMAStatements.S_mo_439503

open MeasureTheory OMA.S_mo_439503

namespace Counter439503

def e₀ : ZPoint := (1, 0)
def e₁ : ZPoint := (0, 1)

theorem mem_cone_axes (x : E) : x ∈ cone e₀ e₁ ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  change (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      x 0 = a * ((1 : ℤ) : ℝ) + b * ((0 : ℤ) : ℝ) ∧
      x 1 = a * ((0 : ℤ) : ℝ) + b * ((1 : ℤ) : ℝ)) ↔ _
  simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero, zero_add]
  constructor
  · rintro ⟨a, b, ha, hb, h0, h1⟩
    exact ⟨h0 ▸ ha, h1 ▸ hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨x 0, x 1, ha, hb, rfl, rfl⟩

theorem closed_cone_axes : IsClosed (cone e₀ e₁) := by
  have he : cone e₀ e₁ = {x | 0 ≤ x 0} ∩ {x | 0 ≤ x 1} := by
    ext x
    exact mem_cone_axes x
  rw [he]
  exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1))

theorem mem_shell_axes {m : ℕ} {z : ZPoint} (h0 : 0 ≤ z.1) (h1 : 0 ≤ z.2)
    (he : z.1^2 + z.2^2 = (m : ℤ)) : z ∈ shell e₀ e₁ m := by
  classical
  have hm : (0 : ℤ) ≤ m := by positivity
  have bound (x : ℤ) (hx : 0 ≤ x) (hsq : x^2 ≤ (m : ℤ)) : x ≤ (m : ℤ) + 1 := by
    apply (sq_le_sq₀ hx (by positivity)).mp
    nlinarith [sq_nonneg (m : ℤ)]
  unfold shell
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨⟨⟨by omega, bound _ h0 (by nlinarith [sq_nonneg z.2])⟩,
    ⟨by omega, bound _ h1 (by nlinarith [sq_nonneg z.1])⟩⟩, he, (mem_cone_axes _).2 ?_⟩
  change 0 ≤ (z.1 : ℝ) ∧ 0 ≤ (z.2 : ℝ)
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

theorem large_shell (n : ℕ) : ∃ m : ℕ, 0 < m ∧ Even m ∧ n ≤ (shell e₀ e₁ m).card := by
  let t (j : ℕ) := j + 1
  let d (j : ℕ) := (t j)^2 + 1
  let r := 2 * ∏ j ∈ Finset.range n, d j
  have hr : 0 < r := by
    unfold r
    exact Nat.mul_pos (by decide) (Finset.prod_pos (fun j _ => by unfold d; positivity))
  let q (j : ℕ) := r / d j
  have hq (j : ℕ) (hj : j < n) : d j * q j = r := by
    apply Nat.mul_div_cancel'
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem d (Finset.mem_range.mpr hj)) 2
  have hqZ (j : ℕ) (hj : j < n) : ((t j : ℤ)^2 + 1) * (q j : ℤ) = (r : ℤ) := by
    have hh := hq j hj
    dsimp only [d] at hh
    exact_mod_cast hh
  let p (j : ℕ) : ZPoint := (((t j : ℤ)^2 - 1) * (q j : ℤ), 2 * (t j : ℤ) * (q j : ℤ))
  refine ⟨r^2, by positivity, ?_, ?_⟩
  · have hEven : Even r := ⟨∏ j ∈ Finset.range n, d j, two_mul _⟩
    simpa only [pow_two] using hEven.mul_right r
  · apply Finset.le_card_of_inj_on_range p
    · intro j hj
      have ht : (1 : ℤ) ≤ (t j : ℤ) := by dsimp [t]; omega
      apply mem_shell_axes (mul_nonneg (by nlinarith) (by positivity)) (by dsimp [p]; positivity)
      change (((t j : ℤ)^2 - 1) * (q j : ℤ))^2 + (2 * (t j : ℤ) * (q j : ℤ))^2 = ((r^2 : ℕ) : ℤ)
      push_cast
      rw [← hqZ j hj]
      ring
    · intro i hi j hj h
      have hfirst (k : ℕ) (hk : k < n) : (p k).1 = (r : ℤ) - 2 * (q k : ℤ) := by
        dsimp only [p]
        linear_combination hqZ k hk
      have hh := congrArg Prod.fst h
      rw [hfirst i hi, hfirst j hj] at hh
      have hqq : q i = q j := by omega
      have hqn : q j ≠ 0 := by
        intro hz
        have hzr : 0 = r := by simpa [hz] using hq j hj
        exact hr.ne' hzr.symm
      have hdd : d i = d j := mul_right_cancel₀ hqn (by rw [← hqq, hq i hi, hqq, hq j hj])
      have hs : (t i)^2 = (t j)^2 := by dsimp only [d] at hdd; omega
      have ht : t i = t j := le_antisymm ((sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp hs.le)
        ((sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp hs.ge)
      dsimp only [t] at ht
      omega

theorem phase_half (x : E) : phase (1/2) (1/2) x =
    Complex.exp (Complex.ofReal (2 * Real.pi * ((1/2) * x 0 + (1/2) * x 1)) * Complex.I) := by
  unfold phase
  congr 1
  push_cast
  ring

theorem phase_even {m : ℕ} (hm : Even m) {z : ZPoint} (hz : z ∈ shell e₀ e₁ m) :
    phase (1/2) (1/2) (loc z) = 1 := by
  classical
  have he := (Finset.mem_filter.mp hz).2.1
  have hcast := congrArg (Int.castRingHom (ZMod 2)) he
  change ((z.1^2 + z.2^2 : ℤ) : ZMod 2) = ((m : ℤ) : ZMod 2) at hcast
  have sq (a : ZMod 2) : a^2 = a := by revert a; decide
  have hzero : (m : ZMod 2) = 0 := by
    obtain ⟨k, hk⟩ := hm
    have hf : (2 : ZMod 2) = 0 := by decide
    rw [hk, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, hf, zero_mul]
  have h0 : ((z.1 + z.2 : ℤ) : ZMod 2) = 0 := by
    simpa only [Int.cast_add, Int.cast_pow, sq, Int.cast_natCast, hzero] using hcast
  obtain ⟨k, hk⟩ := ZMod.intCast_eq_zero_iff_even.mp h0
  have hr : (z.1 : ℝ) + (z.2 : ℝ) = (k : ℝ) + (k : ℝ) := by exact_mod_cast hk
  rw [phase_half]
  change Complex.exp (Complex.ofReal (2 * Real.pi * ((1/2) * (z.1 : ℝ) + (1/2) * (z.2 : ℝ))) * Complex.I) = 1
  have hh : (1/2 : ℝ) * (z.1 : ℝ) + (1/2) * (z.2 : ℝ) = (k : ℝ) := by linarith
  rw [hh, ← Complex.exp_int_mul_two_pi_mul_I k]
  congr 1
  push_cast
  ring

theorem shellSum_even {m : ℕ} (hm : Even m) :
    ‖shellSum e₀ e₁ (1/2) (1/2) m‖ = ((shell e₀ e₁ m).card : ℝ) := by
  unfold shellSum
  rw [Finset.sum_congr rfl (fun _ hz => phase_even hm hz)]
  simp [nsmul_eq_mul]

noncomputable def D (s : ℝ) : Set E := cone e₀ e₁ ∩ Metric.closedBall 0 (Real.sqrt s)
noncomputable def J (s : ℝ) : ℂ := regionIntegral e₀ e₁ (1/2) (1/2) s
noncomputable def V : ℝ := (volume : Measure E).real (Metric.closedBall 0 1)

theorem J_bound {s : ℝ} (hs : 0 ≤ s) : ‖J (s+1) - J s‖ ≤ V := by
  let f := phase (1/2) (1/2)
  have hf (x : E) : ‖f x‖ = 1 := by
    dsimp only [f]
    rw [phase_half]
    exact Complex.norm_exp_ofReal_mul_I _
  have hc : Continuous f := by
    change Continuous (fun x => phase (1/2) (1/2) x)
    simp only [phase_half]
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
        (continuous_const.mul (PiLp.continuous_apply 2 _ 1))))).mul continuous_const)
  have hD (t : ℝ) : IsClosed (D t) := closed_cone_axes.inter Metric.isClosed_closedBall
  let B (t : ℝ) := Metric.closedBall (0 : E) (Real.sqrt t)
  have hF (t : ℝ) : volume (B t) ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  have hB : B s ⊆ B (s+1) := Metric.closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith))
  have hsub : D s ⊆ D (s+1) := Set.inter_subset_inter_right _ hB
  have hi : IntegrableOn f (D (s+1)) volume := hc.continuousOn.integrableOn_compact
    ((isCompact_closedBall (0 : E) _).of_isClosed_subset (hD _) Set.inter_subset_right)
  have hAnn : D (s+1) \ D s ⊆ B (s+1) \ B s := by
    intro x hx
    exact ⟨hx.1.2, fun hh => hx.2 ⟨hx.1.1, hh⟩⟩
  have hannr : (volume : Measure E).real (B (s+1) \ B s) = V := by
    rw [measureReal_sdiff hB Metric.isClosed_closedBall.measurableSet (hF _)]
    dsimp only [B]
    rw [Measure.addHaar_real_closedBall' _ _ (Real.sqrt_nonneg _),
      Measure.addHaar_real_closedBall' _ _ (Real.sqrt_nonneg _), finrank_euclideanSpace_fin]
    change (Real.sqrt (s+1))^2 * V - (Real.sqrt s)^2 * V = V
    rw [Real.sq_sqrt (by linarith : 0 ≤ s+1), Real.sq_sqrt hs]
    ring
  change ‖(∫ x in D (s+1), f x) - ∫ x in D s, f x‖ ≤ V
  rw [← setIntegral_sdiff (hD s).measurableSet hi hsub]
  have hfin : volume (D (s+1) \ D s) < ⊤ := lt_of_le_of_lt
    (measure_mono (Set.sdiff_subset.trans Set.inter_subset_right)) (lt_top_iff_ne_top.mpr (hF (s+1)))
  calc
    _ ≤ 1 * (volume : Measure E).real (D (s+1) \ D s) := norm_setIntegral_le_of_norm_le_const hfin (fun x _ => (hf x).le)
    _ ≤ V := by
      rw [one_mul, ← hannr]
      exact measureReal_mono hAnn (ne_top_of_le_ne_top (hF _) (measure_mono Set.sdiff_subset))

theorem half_nonint (k : ℤ) : (1/2 : ℝ) ≠ (k : ℝ) := by
  intro h
  have ht : 2 * (k : ℝ) = 1 := by linarith
  have hi : 2 * k = 1 := by exact_mod_cast ht
  omega

end Counter439503

open Counter439503

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439503.main) := by
  intro h
  obtain ⟨K, hK⟩ := h e₀ e₁ (by norm_num [e₀,e₁]) (1/2) (1/2) half_nonint half_nonint
  obtain ⟨n, hn⟩ := exists_nat_gt (2*K + V)
  obtain ⟨m, hm, hEven, hcard⟩ := large_shell n
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let A (k : ℕ) : ℂ := ∑ j ∈ Finset.range (k+1), shellSum e₀ e₁ (1/2) (1/2) j
  have hb (k : ℕ) : ‖A k - J (k : ℝ)‖ ≤ K := by
    simpa [A, J] using hK (k : ℝ) (Nat.cast_nonneg k)
  have hj : ‖J (l.succ : ℝ) - J (l : ℝ)‖ ≤ V := by
    rw [Nat.cast_succ]
    exact J_bound (Nat.cast_nonneg l)
  have he : A l.succ - A l = shellSum e₀ e₁ (1/2) (1/2) l.succ := by
    unfold A
    rw [Finset.sum_range_succ]
    abel
  have he' : shellSum e₀ e₁ (1/2) (1/2) l.succ =
      ((A l.succ - J (l.succ : ℝ)) - (A l - J (l : ℝ))) + (J (l.succ : ℝ) - J (l : ℝ)) := by
    rw [← he]
    abel
  have hbound : ‖shellSum e₀ e₁ (1/2) (1/2) l.succ‖ ≤ 2*K + V := by
    rw [he']
    apply (norm_add_le _ _).trans
    have hd := norm_sub_le (A l.succ - J (l.succ : ℝ)) (A l - J (l : ℝ))
    linarith [hb l.succ, hb l]
  rw [shellSum_even hEven] at hbound
  have hcard' : (n : ℝ) ≤ ((shell e₀ e₁ l.succ).card : ℝ) := by exact_mod_cast hcard
  linarith
