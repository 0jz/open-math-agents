import OMAStatements.S_mo_157133

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_157133

noncomputable def atom (k : ℕ) : Path 1 :=
  Fin.lastCases (k : ℝ≥0) (fun _ => 0)

@[simp] lemma atom_last (k : ℕ) : atom k (Fin.last 1) = (k : ℝ≥0) := by
  first | exact Fin.lastCases_last _ _ | rfl

@[simp] lemma atom_one (k : ℕ) : atom k (1 : Fin 2) = (k : ℝ≥0) := atom_last k

@[simp] lemma atom_early (k : ℕ) (i : Fin 1) : atom k i.castSucc = 0 := by
  simp [atom]

lemma atom_grid (k : ℕ) (n : ℕ+) : atom k ∈ grid 1 n := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    refine ⟨k * (n : ℕ), ?_⟩
    have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    simp [Nat.cast_mul, hn.ne']
  | cast i =>
    exact ⟨0, by simp⟩

noncomputable def wt (n : ℕ+) : ℝ := (((n : ℕ) : ℝ) ^ 3)⁻¹

lemma wt_nonneg (n : ℕ+) : 0 ≤ wt n := by
  unfold wt
  positivity

lemma wt_le_one (n : ℕ+) : wt n ≤ 1 := by
  have hn : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  unfold wt
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ hn

noncomputable def seq (n : ℕ+) : ProbabilityMeasure (Path 1) :=
  ⟨ENNReal.ofReal (1 - wt n) • Measure.dirac (atom 0) +
     ENNReal.ofReal (wt n) • Measure.dirac (atom (n : ℕ)), by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (wt_le_one n)) (wt_nonneg n)]
    simp⟩

noncomputable def lim : ProbabilityMeasure (Path 1) := ⟨Measure.dirac (atom 0), inferInstance⟩

lemma seq_support (n : ℕ+) : (seq n : Measure (Path 1)) (grid 1 n)ᶜ = 0 := by
  have h (k : ℕ) : Measure.dirac (atom k) (grid 1 n)ᶜ = 0 := by
    rw [Measure.dirac_apply]
    simp [Set.indicator, atom_grid k n]
  change (_ • Measure.dirac (atom 0) + _ • Measure.dirac (atom (n : ℕ))) (grid 1 n)ᶜ = 0
  simp [Measure.add_apply, Measure.smul_apply, h]

lemma seq_integrable (n : ℕ+) (f : Path 1 → ℝ) : Integrable f (seq n : Measure (Path 1)) := by
  change Integrable f (_ • Measure.dirac (atom 0) + _ • Measure.dirac (atom (n : ℕ)))
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

lemma seq_integral (n : ℕ+) (f : Path 1 → ℝ) :
    (∫ x, f x ∂(seq n : Measure (Path 1))) = (1 - wt n) * f (atom 0) + wt n * f (atom (n : ℕ)) := by
  change (∫ x, f x ∂(ENNReal.ofReal (1 - wt n) • Measure.dirac (atom 0) +
     ENNReal.ofReal (wt n) • Measure.dirac (atom (n : ℕ)))) = _
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp [ENNReal.toReal_ofReal, sub_nonneg.mpr (wt_le_one n), wt_nonneg, smul_eq_mul]

lemma seq_lintegral (n : ℕ+) (f : Path 1 → ℝ≥0∞) :
    (∫⁻ x, f x ∂(seq n : Measure (Path 1))) =
      ENNReal.ofReal (1 - wt n) * f (atom 0) + ENNReal.ofReal (wt n) * f (atom (n : ℕ)) := by
  change (∫⁻ x, f x ∂(ENNReal.ofReal (1 - wt n) • Measure.dirac (atom 0) +
     ENNReal.ofReal (wt n) • Measure.dirac (atom (n : ℕ)))) = _
  simp [smul_eq_mul]

lemma wt_tendsto : Tendsto wt atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ+ => (n : ℕ)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b.succPNat] with n hn
    exact (Nat.le_succ b).trans (show b.succ ≤ (n : ℕ) from hn)
  have hh := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h
  convert hh.pow 3 using 1
  · ext n
    exact (inv_pow _ _).symm
  · simp

lemma seq_tendsto : Tendsto seq atTop (𝓝 lim) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  obtain ⟨C, hC⟩ := map_bounded f
  have ht : Tendsto (fun n : ℕ+ => wt n * (f (atom (n : ℕ)) - f (atom 0))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => wt n * C)
    · intro n
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (wt_nonneg n)]
      apply mul_le_mul_of_nonneg_left _ (wt_nonneg n)
      simpa only [Real.dist_eq, Real.norm_eq_abs] using hC (atom (n : ℕ)) (atom 0)
    · simpa using wt_tendsto.mul_const C
  have ht' := (tendsto_const_nhds (x := f (atom 0))).add ht
  simp only [add_zero] at ht'
  change Tendsto _ _ (𝓝 (∫ x, f x ∂Measure.dirac (atom 0)))
  rw [integral_dirac]
  convert ht' using 1
  ext n
  rw [seq_integral]
  ring

lemma seq_early (i : Fin 1) :
    Tendsto (fun A : ℝ => ⨆ n : ℕ+,
      ∫⁻ ω in {ω : Path 1 | A < (ω i.castSucc : ℝ)},
        (ω i.castSucc : ℝ≥0∞) ∂(seq n : Measure (Path 1))) atTop (𝓝 0) := by
  have h (A : ℝ) (n : ℕ+) :
      (∫⁻ ω in {ω : Path 1 | A < (ω i.castSucc : ℝ)},
        (ω i.castSucc : ℝ≥0∞) ∂(seq n : Measure (Path 1))) = 0 := by
    apply le_antisymm _ bot_le
    calc
      _ ≤ ∫⁻ ω, (ω i.castSucc : ℝ≥0∞) ∂(seq n : Measure (Path 1)) := setLIntegral_le_lintegral _ _
      _ = 0 := by rw [seq_lintegral]; simp
  simp only [h, iSup_const]
  exact tendsto_const_nhds

lemma wt_mul_cube (n : ℕ+) : wt n * ((n : ℕ) : ℝ) ^ 3 = 1 := by
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  exact inv_mul_cancel₀ (pow_ne_zero _ hn.ne')

lemma rpow_cube (x : ℝ) : Real.rpow x 3 = x ^ (3 : ℕ) := Real.rpow_natCast x 3

lemma seq_moment : (⨆ n : ℕ+,
    ∫⁻ ω, ENNReal.ofReal (Real.rpow (ω (Fin.last 1) : ℝ) 3)
      ∂(seq n : Measure (Path 1))) < ⊤ := by
  refine lt_of_le_of_lt (iSup_le fun n => ?_) ENNReal.one_lt_top
  have h0 : ENNReal.ofReal (Real.rpow (atom 0 (Fin.last 1) : ℝ) 3) = 0 := by simp
  have hn : ENNReal.ofReal (Real.rpow (atom (n : ℕ) (Fin.last 1) : ℝ) 3) =
      ENNReal.ofReal (((n : ℕ) : ℝ) ^ (3 : ℕ)) := by
    rw [atom_last, NNReal.coe_natCast, rpow_cube]
  rw [seq_lintegral, h0, hn, mul_zero, zero_add, ← ENNReal.ofReal_mul (wt_nonneg n),
    wt_mul_cube, ENNReal.ofReal_one]

lemma cube_mem : (fun x : ℝ≥0 => (x : ℝ) ^ (3 : ℕ)) ∈ H 3 := by
  refine ⟨by fun_prop, 1, fun x => ?_⟩
  rw [rpow_cube, one_mul, abs_of_nonneg (by positivity)]
  linarith

end OMA.S_mo_157133

open OMA.S_mo_157133 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157133.main) := by
  intro h
  have hc := h 1 3 (by norm_num) seq lim
    (fun n => ⟨seq_support n, seq_integrable n _⟩) seq_tendsto seq_early seq_moment _ cube_mem
  have hOne (n : ℕ+) : (∫ ω : Path 1, (ω (Fin.last 1) : ℝ) ^ (3 : ℕ)
      ∂(seq n : Measure (Path 1))) = 1 := by
    rw [seq_integral]
    simpa using wt_mul_cube n
  have hZero : (∫ ω : Path 1, (ω (Fin.last 1) : ℝ) ^ (3 : ℕ)
      ∂(lim : Measure (Path 1))) = 0 := by
    change (∫ ω : Path 1, (ω (Fin.last 1) : ℝ) ^ (3 : ℕ) ∂Measure.dirac (atom 0)) = _
    simp
  have hc' : Tendsto (fun _ : ℕ+ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [hOne, hZero] using hc
  have he := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ+))) hc'
  norm_num at he
