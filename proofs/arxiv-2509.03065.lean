import OMAStatements.S_arxiv_2509_03065
import Mathlib

namespace OMA.Aux250903065

open scoped Nat

lemma hasSum_of_eq {f g : ℕ → ℝ} {a b : ℝ} (h : HasSum g b) (hf : ∀ n, f n = g n)
    (hab : a = b) : HasSum f a := by
  have hfg : f = g := funext hf
  rw [hfg, hab]; exact h

/-- falling factorial as a real polynomial expression -/
noncomputable def ff (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => (x - (j : ℝ)) * ff x j

lemma ff_zero (x : ℝ) : ff x 0 = 1 := rfl

lemma ff_succ (x : ℝ) (j : ℕ) : ff x (j + 1) = (x - (j : ℝ)) * ff x j := rfl

lemma ff_eq (n j : ℕ) : ff (n : ℝ) j = ((n.descFactorial j : ℕ) : ℝ) := by
  induction j with
  | zero => simp [ff]
  | succ j ih =>
    rw [ff, ih, Nat.descFactorial_succ]
    rcases le_or_gt j n with h | h
    · push_cast [Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_of_lt h]; simp

lemma hasSum_ff (j : ℕ) :
    HasSum (fun n : ℕ => ff (n : ℝ) j * ((n ! : ℕ) : ℝ)⁻¹) (Real.exp 1) := by
  refine (hasSum_nat_add_iff' j).mp ?_
  have h0 : ∑ i ∈ Finset.range j, ff (i : ℝ) j * ((i ! : ℕ) : ℝ)⁻¹ = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [ff_eq, Nat.descFactorial_of_lt (Finset.mem_range.mp hi)]; simp
  rw [h0, sub_zero]
  have h1 := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h1
  refine hasSum_of_eq h1 (fun n => ?_) rfl
  rw [ff_eq, one_pow, one_div]
  have h2 : (n + j - j)! * (n + j).descFactorial j = (n + j)! :=
    Nat.factorial_mul_descFactorial (Nat.le_add_left j n)
  rw [Nat.add_sub_cancel] at h2
  have h3 : ((n ! : ℕ) : ℝ) * (((n + j).descFactorial j : ℕ) : ℝ) = (((n + j)! : ℕ) : ℝ) := by
    exact_mod_cast h2
  have hn : ((n ! : ℕ) : ℝ) ≠ 0 := by positivity
  have hnj : (((n + j)! : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← h3]
  field_simp

/-- the unnormalised variable `U + α V` -/
noncomputable def W (α : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) + α * (((n : ℝ) - 1) ^ 2 - n)

lemma integral_S (α : ℝ) (k : ℕ) (P : ℝ)
    (h : HasSum (fun n : ℕ => W α n ^ k * ((n ! : ℕ) : ℝ)⁻¹) (Real.exp 1 * P)) :
    ∫ n, OMA.S_arxiv_2509_03065.S α n ^ k ∂(ProbabilityTheory.poissonMeasure 1)
      = ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ k * P := by
  rw [ProbabilityTheory.integral_poissonMeasure]
  refine HasSum.tsum_eq ?_
  have h' := h.mul_left (Real.exp (-1) * ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ k)
  refine hasSum_of_eq h' (fun n => ?_) ?_
  · simp only [OMA.S_arxiv_2509_03065.S, W, smul_eq_mul, NNReal.coe_one, one_pow, mul_one]
    rw [mul_pow]
    ring
  · have he : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]; simp
    calc ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ k * P
        = (Real.exp (-1) * Real.exp 1) * (((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ k * P) := by
          rw [he, one_mul]
      _ = _ := by ring

lemma sum2 (α : ℝ) :
    HasSum (fun n : ℕ => W α n ^ 2 * ((n ! : ℕ) : ℝ)⁻¹) (Real.exp 1 * (1 + 2 * α ^ 2)) := by
  have h := ((hasSum_ff 0).mul_left (1 - 2 * α + α ^ 2)).add
    (((hasSum_ff 1).mul_left (-1 + 2 * α)).add
    (((hasSum_ff 2).mul_left (1 - 2 * α)).add
    (((hasSum_ff 3).mul_left (2 * α)).add
    ((hasSum_ff 4).mul_left (α ^ 2)))))
  refine hasSum_of_eq h (fun n => ?_) ?_
  · simp only [ff_succ, ff_zero, W]
    push_cast
    ring
  · ring

lemma sum3 (α : ℝ) :
    HasSum (fun n : ℕ => W α n ^ 3 * ((n ! : ℕ) : ℝ)⁻¹)
      (Real.exp 1 * (1 + 6 * α + 12 * α ^ 2 + 12 * α ^ 3)) := by
  have h := ((hasSum_ff 0).mul_left (-1 + 3 * α - 3 * α ^ 2 + α ^ 3)).add
    (((hasSum_ff 1).mul_left (1 - 3 * α + 3 * α ^ 2 - 2 * α ^ 3)).add
    (((hasSum_ff 2).mul_left (α ^ 3)).add
    (((hasSum_ff 3).mul_left (1 + 3 * α)).add
    (((hasSum_ff 4).mul_left (3 * α + 9 * α ^ 2 + 5 * α ^ 3)).add
    (((hasSum_ff 5).mul_left (3 * α ^ 2 + 6 * α ^ 3)).add
    ((hasSum_ff 6).mul_left (α ^ 3)))))))
  refine hasSum_of_eq h (fun n => ?_) ?_
  · simp only [ff_succ, ff_zero, W]
    push_cast
    ring
  · ring

lemma sum4 (α : ℝ) :
    HasSum (fun n : ℕ => W α n ^ 4 * ((n ! : ℕ) : ℝ)⁻¹)
      (Real.exp 1 * (4 + 24 * α + 108 * α ^ 2 + 224 * α ^ 3 + 212 * α ^ 4)) := by
  have h := ((hasSum_ff 0).mul_left (1 - 4 * α + 6 * α ^ 2 - 4 * α ^ 3 + α ^ 4)).add
    (((hasSum_ff 1).mul_left (-1 + 4 * α - 6 * α ^ 2 + 4 * α ^ 3)).add
    (((hasSum_ff 2).mul_left (1 - 4 * α + 6 * α ^ 2 - 4 * α ^ 3)).add
    (((hasSum_ff 3).mul_left (2 + 8 * α + 4 * α ^ 3)).add
    (((hasSum_ff 4).mul_left (1 + 16 * α + 54 * α ^ 2 + 60 * α ^ 3 + 26 * α ^ 4)).add
    (((hasSum_ff 5).mul_left (4 * α + 42 * α ^ 2 + 116 * α ^ 3 + 96 * α ^ 4)).add
    (((hasSum_ff 6).mul_left (6 * α ^ 2 + 44 * α ^ 3 + 72 * α ^ 4)).add
    (((hasSum_ff 7).mul_left (4 * α ^ 3 + 16 * α ^ 4)).add
    ((hasSum_ff 8).mul_left (α ^ 4)))))))))
  refine hasSum_of_eq h (fun n => ?_) ?_
  · simp only [ff_succ, ff_zero, W]
    push_cast
    ring
  · ring

end OMA.Aux250903065

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03065.main := by
  have hcont : ContinuousOn
      (fun α : ℝ => 1 + 24 * α + 96 * α ^ 2 + 224 * α ^ 3 + 200 * α ^ 4)
      (Set.Icc (-1 / 10 : ℝ) 0) := by fun_prop
  have hivt := intermediate_value_Icc (show (-1 / 10 : ℝ) ≤ 0 by norm_num) hcont
  have hmem : (0 : ℝ) ∈ Set.Icc
      ((fun α : ℝ => 1 + 24 * α + 96 * α ^ 2 + 224 * α ^ 3 + 200 * α ^ 4) (-1 / 10))
      ((fun α : ℝ => 1 + 24 * α + 96 * α ^ 2 + 224 * α ^ 3 + 200 * α ^ 4) 0) := by
    constructor <;> norm_num
  obtain ⟨α, ⟨hα1, hα2⟩, hα⟩ := hivt hmem
  have hα' : 1 + 24 * α + 96 * α ^ 2 + 224 * α ^ 3 + 200 * α ^ 4 = 0 := hα
  have hpos : (0 : ℝ) < 1 + 2 * α ^ 2 := by positivity
  have hs : Real.sqrt (1 + 2 * α ^ 2) ^ 2 = 1 + 2 * α ^ 2 := Real.sq_sqrt hpos.le
  have hs0 : Real.sqrt (1 + 2 * α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨α, ?_, ?_, ?_⟩
  · rw [OMA.Aux250903065.integral_S α 2 _ (OMA.Aux250903065.sum2 α), inv_pow, hs]
    exact inv_mul_cancel₀ hpos.ne'
  · rw [OMA.Aux250903065.integral_S α 4 _ (OMA.Aux250903065.sum4 α), inv_pow]
    have hs4 : Real.sqrt (1 + 2 * α ^ 2) ^ 4 = (1 + 2 * α ^ 2) ^ 2 := by
      calc Real.sqrt (1 + 2 * α ^ 2) ^ 4 = (Real.sqrt (1 + 2 * α ^ 2) ^ 2) ^ 2 := by ring
        _ = (1 + 2 * α ^ 2) ^ 2 := by rw [hs]
    rw [hs4, inv_mul_eq_div, div_eq_iff (by positivity)]
    linear_combination hα'
  · rw [OMA.Aux250903065.integral_S α 3 _ (OMA.Aux250903065.sum3 α)]
    have hP : 0 < 1 + 6 * α + 12 * α ^ 2 + 12 * α ^ 3 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ α + 1 / 10) (sq_nonneg α)]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hs0)) hP.ne'
