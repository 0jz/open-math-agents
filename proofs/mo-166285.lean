import OMAStatements.S_mo_166285
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_166285.main := by
  intro a L hs hL
  classical
  set f : ℝ → ℝ := fun x => ∑' k, a k * x ^ k with hf
  let S : ℕ → Finset ℕ := fun n => (Finset.range (n + 1)).filter fun (r : ℕ) =>
    ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1
  have hrad : ∀ n, OMA.S_mo_166285.radius a n = (S n).sup id := by
    intro n; unfold OMA.S_mo_166285.radius; congr
  have hmem : ∀ n, OMA.S_mo_166285.radius a n ∈ S n := by
    intro n
    rw [hrad]
    have hne : (S n).Nonempty := ⟨0, by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, fun k hk => ?_⟩
      simp [zero_pow (by omega : k ≠ 0)]⟩
    obtain ⟨r, hr, he⟩ := Finset.exists_mem_eq_sup _ hne id
    rw [he]; exact hr
  have hbound : ∀ n, ∀ k > n, |a k| * (2 * (OMA.S_mo_166285.radius a n : ℝ)) ^ k ≤ 1 := by
    intro n
    have := hmem n
    simp only [S, Finset.mem_filter] at this
    exact this.2
  -- radius tends to infinity
  have hradtop : Tendsto (OMA.S_mo_166285.radius a) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    have ht := (hs (2 * (R : ℝ))).tendsto_atTop_zero
    have hev : ∀ᶠ k in atTop, |a k * (2 * (R : ℝ)) ^ k| ≤ 1 := by
      have := ht.norm
      simp only [norm_zero] at this
      exact (this.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))).mono fun k hk => by
        simpa using hk
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    refine ⟨max R K, fun n hn => ?_⟩
    rw [hrad]
    have hR : R ∈ S n := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, fun k hk => ?_⟩
      have := hK k (by omega)
      rw [abs_mul] at this
      calc |a k| * (2 * (R : ℝ)) ^ k = |a k| * |(2 * (R : ℝ)) ^ k| := by
            rw [abs_of_nonneg (pow_nonneg (by positivity : (0:ℝ) ≤ 2 * (R : ℝ)) _)]
        _ ≤ 1 := this
    exact Finset.le_sup (f := id) hR
  have hfr : Tendsto (fun n => f (OMA.S_mo_166285.radius a n)) atTop (𝓝 L) :=
    hL.comp (tendsto_natCast_atTop_atTop.comp hradtop)
  -- tail estimate
  set T : ℕ → ℝ := fun n => ∑' k, a (k + (n + 1)) * (OMA.S_mo_166285.radius a n : ℝ) ^ (k + (n + 1))
    with hT
  have hsplit : ∀ n, f (OMA.S_mo_166285.radius a n) = OMA.S_mo_166285.approximation a n + T n := by
    intro n
    simp only [hf, hT, OMA.S_mo_166285.approximation]
    exact ((hs _).sum_add_tsum_nat_add (n + 1)).symm
  have hTb : ∀ n, ‖T n‖ ≤ (1/2 : ℝ) ^ (n + 1) * (1 - 1/2)⁻¹ := by
    intro n
    have hg : HasSum (fun k : ℕ => (1/2 : ℝ) ^ (n + 1) * (1/2) ^ k) ((1/2 : ℝ) ^ (n + 1) * (1 - 1/2)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine tsum_of_norm_bounded hg fun k => ?_
    have hb := hbound n (k + (n + 1)) (by omega)
    set r : ℝ := (OMA.S_mo_166285.radius a n : ℝ)
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 _), ← pow_add]
    rw [mul_pow] at hb
    have h2 : (0:ℝ) < 2 ^ (k + (n + 1)) := by positivity
    have : |a (k + (n + 1))| * r ^ (k + (n + 1)) * 2 ^ (k + (n + 1)) ≤ 1 := by
      linarith [show |a (k + (n + 1))| * (2 ^ (k + (n + 1)) * r ^ (k + (n + 1))) =
        |a (k + (n + 1))| * r ^ (k + (n + 1)) * 2 ^ (k + (n + 1)) by ring]
    rw [show ((1:ℝ)/2) ^ (n + 1 + k) = 1 / 2 ^ (k + (n + 1)) by
      rw [div_pow, one_pow, add_comm]]
    rw [le_div_iff₀ h2]; exact this
  have hT0 : Tendsto T atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) hTb ?_
    have : Tendsto (fun n : ℕ => (1/2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa using this.mul_const ((1 - 1/2 : ℝ)⁻¹)
  have := hfr.sub hT0
  simp only [sub_zero] at this
  refine this.congr fun n => ?_
  rw [hsplit]; ring

