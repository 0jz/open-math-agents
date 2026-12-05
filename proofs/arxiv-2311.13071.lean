import OMAStatements.S_arxiv_2311_13071
import Mathlib

namespace OMAHelp_2311_13071

open OMA.S_arxiv_2311_13071

theorem h_zero (t x : ℝ) : h 0 t x = 1 := by
  simp [h]

theorem h_one (t x : ℝ) : h 1 t x = x := by
  simp [h, Finset.sum_range_succ, Nat.descFactorial]

theorem h_hasDerivAt_x (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun y => h (n + 1) t y) (((n : ℝ) + 1) * h n t x) x := by
  unfold h
  have H : ∀ k ∈ Finset.range (n + 1 + 1),
      HasDerivAt (fun y : ℝ => ((n + 1).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ)
          * (-t / 2) ^ k * y ^ (n + 1 - 2 * k))
        (((n + 1).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k
          * (((n + 1 - 2 * k : ℕ) : ℝ) * x ^ (n + 1 - 2 * k - 1))) x := by
    intro k _
    exact (hasDerivAt_pow _ x).const_mul _
  have H2 := HasDerivAt.fun_sum H
  refine H2.congr_deriv ?_
  symm
  rw [Finset.sum_range_succ _ (n + 1)]
  have hz : (n + 1).descFactorial (2 * (n + 1)) = 0 :=
    Nat.descFactorial_of_lt (by omega)
  rw [hz, Finset.mul_sum]
  simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
  refine Finset.sum_congr rfl ?_
  intro k _
  have e := Nat.succ_descFactorial n (2 * k)
  have e' : ((n + 1 - 2 * k : ℕ) : ℝ) * ((n + 1).descFactorial (2 * k) : ℝ)
      = ((n : ℝ) + 1) * (n.descFactorial (2 * k) : ℝ) := by exact_mod_cast e
  have e2 : n + 1 - 2 * k - 1 = n - 2 * k := by omega
  rw [e2]
  linear_combination (-((-t / 2) ^ k * x ^ (n - 2 * k) / (k.factorial : ℝ))) * e'

theorem h_hasDerivAt_t (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => h (n + 2) s x) (-(((n : ℝ) + 2) * ((n : ℝ) + 1) / 2) * h n t x) t := by
  unfold h
  have hs : HasDerivAt (fun s : ℝ => -s / 2) (-1 / 2 : ℝ) t :=
    ((hasDerivAt_id t).neg.div_const 2)
  have H : ∀ k ∈ Finset.range (n + 2 + 1),
      HasDerivAt (fun s : ℝ => ((n + 2).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ)
          * (-s / 2) ^ k * x ^ (n + 2 - 2 * k))
        (((n + 2).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ)
          * ((k : ℝ) * (-t / 2) ^ (k - 1) * (-1 / 2)) * x ^ (n + 2 - 2 * k)) t := by
    intro k _
    exact ((hs.fun_pow k).const_mul _).mul_const _
  have H2 := HasDerivAt.fun_sum H
  refine H2.congr_deriv ?_
  symm
  rw [Finset.sum_range_succ' _ (n + 2), Finset.sum_range_succ _ (n + 1)]
  have hz : (n + 2).descFactorial (2 * (n + 1 + 1)) = 0 :=
    Nat.descFactorial_of_lt (by omega)
  rw [hz, Finset.mul_sum]
  simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, mul_zero]
  refine Finset.sum_congr rfl ?_
  intro k _
  have e : (n + 2).descFactorial (2 * (k + 1)) = (n + 2) * ((n + 1) * n.descFactorial (2 * k)) := by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, show n + 2 = n + 1 + 1 by ring,
      Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
  have e2 : n + 2 - 2 * (k + 1) = n - 2 * k := by omega
  have e3 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [e, e2, e3]
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp

theorem h_genfun (α t x : ℝ) :
    HasSum (fun n : ℕ => α ^ n / (n.factorial : ℝ) * h n t x)
      (Real.exp (α * x - α ^ 2 * t / 2)) := by
  set a : ℕ → ℝ := fun m => (α * x) ^ m / (m.factorial : ℝ) with ha_def
  set c : ℕ → ℝ := fun k => (-(α ^ 2 * t / 2)) ^ k / (k.factorial : ℝ) with hc_def
  set b : ℕ → ℝ := fun j => if j % 2 = 0 then c (j / 2) else 0 with hb_def
  have ha : HasSum a (Real.exp (α * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (α * x)
  have hc : HasSum c (Real.exp (-(α ^ 2 * t / 2))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-(α ^ 2 * t / 2))
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := by
    intro p q hpq
    simp only at hpq
    omega
  have hb : HasSum b (Real.exp (-(α ^ 2 * t / 2))) := by
    refine (hinj.hasSum_iff ?_).mp ?_
    · intro j hj
      have hj2 : j % 2 ≠ 0 := by
        intro h0
        exact hj ⟨j / 2, by simp only; omega⟩
      simp [hb_def, hj2]
    · have hbc : b ∘ (fun k : ℕ => 2 * k) = c := by
        funext k
        simp [hb_def]
      rw [hbc]
      exact hc
  have han : Summable (fun m => ‖a m‖) := summable_norm_iff.mpr ha.summable
  have hbn : Summable (fun m => ‖b m‖) := summable_norm_iff.mpr hb.summable
  have hprod := hasSum_sum_range_mul_of_summable_norm hbn han
  rw [hb.tsum_eq, ha.tsum_eq, ← Real.exp_add] at hprod
  have hexp : -(α ^ 2 * t / 2) + α * x = α * x - α ^ 2 * t / 2 := by ring
  rw [hexp] at hprod
  have key : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), b j * a (n - j)
      = α ^ n / (n.factorial : ℝ) * h n t x := by
    intro n
    unfold h
    rw [Finset.mul_sum]
    have h1 : ∀ k ∈ Finset.range (n + 1),
        α ^ n / (n.factorial : ℝ) * ((n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ)
          * (-t / 2) ^ k * x ^ (n - 2 * k))
        = if 2 * k ≤ n then c k * a (n - 2 * k) else 0 := by
      intro k _
      split_ifs with hk
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        have e := Nat.factorial_mul_descFactorial (show 2 * k ≤ 2 * k + m by omega)
        rw [Nat.add_sub_cancel_left] at e
        have e' : ((2 * k + m).factorial : ℝ)
            = (m.factorial : ℝ) * ((2 * k + m).descFactorial (2 * k) : ℝ) := by
          exact_mod_cast e.symm
        have hm : (m.factorial : ℝ) ≠ 0 := by positivity
        have hk' : (k.factorial : ℝ) ≠ 0 := by positivity
        have hD : ((2 * k + m).descFactorial (2 * k) : ℝ) ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at e'
          exact (by positivity : ((2 * k + m).factorial : ℝ) ≠ 0) e'
        rw [Nat.add_sub_cancel_left, e']
        simp only [ha_def, hc_def]
        field_simp
        ring
      · rw [Nat.descFactorial_of_lt (by omega)]
        simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have h2 : ∀ j ∈ Finset.range (n + 1), b j * a (n - j)
        = if j % 2 = 0 then c (j / 2) * a (n - j) else 0 := by
      intro j _
      simp only [hb_def]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun j => j / 2) (fun k => 2 * k) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      show 2 * (j / 2) = j
      omega
    · intro k hk
      show 2 * k / 2 = k
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hjj : 2 * (j / 2) = j := by omega
      show c (j / 2) * a (n - j) = c (j / 2) * a (n - 2 * (j / 2))
      rw [hjj]
  have hfun : (fun n : ℕ => α ^ n / (n.factorial : ℝ) * h n t x)
      = fun n => ∑ j ∈ Finset.range (n + 1), b j * a (n - j) :=
    funext fun n => (key n).symm
  rw [hfun]
  exact hprod

end OMAHelp_2311_13071

open OMAHelp_2311_13071 OMA.S_arxiv_2311_13071 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_13071.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact h_genfun
  · intro t x
    exact ⟨h_zero t x, h_one t x⟩
  · intro n t x
    rcases n with _ | _ | n
    · simp [h_zero]
    · simp [h_one]
    · have e1 : deriv (fun s => h (n + 1 + 1) s x) t = _ := (h_hasDerivAt_t n t x).deriv
      have e2 : (fun y => deriv (fun z => h (n + 1 + 1) t z) y)
          = fun y => (((n + 1 : ℕ) : ℝ) + 1) * h (n + 1) t y :=
        funext fun y => (h_hasDerivAt_x (n + 1) t y).deriv
      have e3 : deriv (fun y => (((n + 1 : ℕ) : ℝ) + 1) * h (n + 1) t y) x = _ :=
        ((h_hasDerivAt_x n t x).const_mul _).deriv
      rw [e1, e2, e3]
      push_cast
      ring
  · intro n t x hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    exact (h_hasDerivAt_x m t x).deriv
  · intro n hn
    unfold h
    refine Finset.sum_eq_zero ?_
    intro k _
    rcases k with _ | k
    · have hn0 : n ≠ 0 := by omega
      simp [hn0]
    · simp
