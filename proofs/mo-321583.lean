import OMAStatements.S_mo_321583
import Mathlib

private lemma splitSum (a N : ℕ) (q : ℝ) (h : 0 < q) (h' : q < 1) : (∑ n ∈ Finset.Icc 1 N, (n : ℝ)^a / (1-q^n)) = (∑ n ∈ Finset.Icc 1 N, (n : ℝ)^a) + ∑ n ∈ Finset.Icc 1 N, (n : ℝ)^a*q^n/(1-q^n) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := (Finset.mem_Icc.mp hn).1
  have H := pow_lt_one₀ h.le h' (by omega : n ≠ 0)
  field_simp [ne_of_gt (sub_pos.mpr H)]
  ring

private lemma conv (a : ℕ) (q : ℝ) (h : 0 < q) (k : q < 1) : Summable (fun n : ℕ+ => (n : ℝ)^a*q^(n:ℕ)/(1-q^(n:ℕ))) := by
  have H := ((summable_pow_mul_geometric_of_norm_lt_one a (by simpa [Real.norm_eq_abs, abs_of_pos h] using k : ‖q‖ < 1)).div_const (1-q)).subtype (fun n : ℕ => 0 < n)
  apply Summable.of_nonneg_of_le _ _ H
  · intro n
    exact div_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ h.le k.le))
  · intro n
    change _ ≤ (n:ℝ)^a*q^(n:ℕ)/(1-q)
    have t := pow_le_pow_of_le_one h.le k.le (show 1 ≤ (n:ℕ) from n.2)
    simp only [pow_one] at t
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr k) (sub_le_sub_left t 1)

theorem OMA.solution : type_of% @OMA.S_mo_321583.main := by
  intro a q
  constructor
  · intro h
    have p : 0 < q := by linarith
    have u := inv_lt_one_of_one_lt₀ h
    have e (n : ℕ+) : (n:ℝ)^a/(1-q^(n:ℕ)) = -((n:ℝ)^a*q⁻¹^(n:ℕ)/(1-q⁻¹^(n:ℕ))) := by
      rw [inv_pow]
      have H := one_lt_pow₀ h n.ne_zero
      have hn := ne_of_lt (sub_neg.mpr H)
      field_simp [hn, (pow_pos p (n:ℕ)).ne']
      <;> ring
    simp only [e, tsum_neg]
    exact ⟨(conv a _ (inv_pos.mpr p) u).neg, congrArg Neg.neg (tsum_pow_div_one_sub_eq_tsum_sigma (by simpa [Real.norm_eq_abs, abs_of_pos p] using u : ‖q⁻¹‖ < 1) a)⟩
  · intro h k
    refine ⟨?_, fun N => splitSum a N q h k, conv a q h k, tsum_pow_div_one_sub_eq_tsum_sigma (by simpa [Real.norm_eq_abs, abs_of_pos h] using k) a⟩
    intro H
    have T : Summable (fun _ : ℕ+ => (1:ℝ)) := by
      apply Summable.of_nonneg_of_le (fun _ => zero_le_one) _ H
      intro n
      apply (le_div_iff₀ (sub_pos.mpr (pow_lt_one₀ h.le k n.ne_zero))).2
      have hn : 1 ≤ (n:ℝ) := by exact_mod_cast n.2
      have := one_le_pow₀ hn (n := a)
      have := pow_nonneg h.le (n:ℕ)
      linarith
    simpa using (summable_const_iff (β := ℕ+) (1:ℝ)).mp T
