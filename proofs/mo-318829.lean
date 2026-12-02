import OMAStatements.S_mo_318829
import Mathlib

theorem OMA.W233.sumAB (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (sa : Summable a) (sb : Summable b) (m : ℕ) : Summable fun y => a (y + m) * b y := by
  refine Summable.of_nonneg_of_le (fun y => mul_nonneg (ha _) (hb _)) (fun y => ?_)
    (sb.mul_left (∑' n, a n))
  exact mul_le_mul_of_nonneg_right (sa.le_tsum (y + m) (fun j _ => ha j)) (hb y)

theorem OMA.W233.sumS (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (sa : Summable a) (sb : Summable b) : Summable fun k => ∑' y, a (y + k) * b y := by
  have hG : Summable (fun p : ℕ × ℕ => a (p.1 + p.2) * b p.1) := by
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (ha _) (hb _))]
    have h1 : ∀ y, Summable fun k => a (y + k) := by
      intro y
      have := (summable_nat_add_iff y).2 sa
      simpa [add_comm] using this
    refine ⟨fun y => ?_, ?_⟩
    · have h4 := (h1 y).mul_right (b y)
      exact h4
    refine Summable.of_nonneg_of_le (fun y => tsum_nonneg fun k => mul_nonneg (ha _) (hb _))
      (fun y => ?_) (sb.mul_left (∑' n, a n))
    show ∑' k, a (y + k) * b y ≤ _
    rw [tsum_mul_right]
    refine mul_le_mul_of_nonneg_right ?_ (hb y)
    have hinj : Function.Injective (fun k : ℕ => y + k) := add_right_injective y
    have h3 := tsum_comp_le_tsum_of_inj sa ha hinj
    exact h3
  exact hG.prod_symm.prod

theorem OMA.W233.core (a b : ℕ → ℝ) (m1 m2 : ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (sa : Summable a) (sb : Summable b)
    (ra : ∀ n : ℕ, ((n : ℝ) + 1) * a (n + 1) = m1 * a n)
    (rb : ∀ n : ℕ, ((n : ℝ) + 1) * b (n + 1) = m2 * b n) :
    ∑' k : ℕ, (k : ℝ) * ∑' y, a (y + k) * b y =
      (m1 - m2) * (∑' k, ∑' y, a (y + k) * b y) + m2 * (∑' y, a y * b y)
        + m2 * ∑' y, a (y + 1) * b y := by
  have sb' : Summable fun n : ℕ => (n : ℝ) * b n := by
    rw [← summable_nat_add_iff 1]
    have : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * b (n + 1)) = fun n => m2 * b n := by
      funext n; push_cast; exact rb n
    rw [this]; exact sb.mul_left _
  have hb' : ∀ n : ℕ, 0 ≤ (n : ℝ) * b n := fun n => mul_nonneg (Nat.cast_nonneg n) (hb n)
  have sS := OMA.W233.sumS a b ha hb sa sb
  have key : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * ∑' y, a (y + (k + 1)) * b y =
      m1 * (∑' y, a (y + k) * b y) - m2 * ∑' y, a (y + (k + 2)) * b y := by
    intro k
    have s1 := OMA.W233.sumAB a b ha hb sa sb k
    have s2 := OMA.W233.sumAB a (fun n : ℕ => (n : ℝ) * b n) ha hb' sa sb' (k + 1)
    have e1 : ∑' y : ℕ, a (y + (k + 1)) * ((y : ℝ) * b y) = m2 * ∑' y, a (y + (k + 2)) * b y := by
      rw [s2.tsum_eq_zero_add, ← tsum_mul_left]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
      refine tsum_congr fun y => ?_
      have := rb y
      have e : y + 1 + (k + 1) = y + (k + 2) := by ring
      rw [e]; push_cast
      linear_combination (a (y + (k + 2))) * this
    rw [← e1, ← tsum_mul_left, ← tsum_mul_left, ← (s1.mul_left m1).tsum_sub s2]
    refine tsum_congr fun y => ?_
    have := ra (y + k)
    have e : y + k + 1 = y + (k + 1) := by ring
    rw [e] at this
    push_cast at this ⊢
    linear_combination (b y) * this
  have sT1 : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ∑' y, a (y + (k + 1)) * b y := by
    have : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ∑' y, a (y + (k + 1)) * b y) =
        fun k => m1 * (∑' y, a (y + k) * b y) - m2 * ∑' y, a (y + (k + 2)) * b y := by
      funext k; exact key k
    rw [this]
    exact (sS.mul_left m1).sub (((summable_nat_add_iff 2).2 sS).mul_left m2)
  have sT : Summable fun k : ℕ => (k : ℝ) * ∑' y, a (y + k) * b y :=
    (summable_nat_add_iff 1).1 sT1
  rw [sT.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  rw [tsum_congr key, (sS.mul_left m1).tsum_sub (((summable_nat_add_iff 2).2 sS).mul_left m2),
    tsum_mul_left, tsum_mul_left]
  have h2 := sS.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero] at h2
  rw [← h2]
  ring

theorem OMA.W233.pm (μ : NNReal) (n : ℕ) :
    OMA.S_mo_318829.poissonMass μ n = Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / (n.factorial : ℝ) := by
  unfold OMA.S_mo_318829.poissonMass
  exact ProbabilityTheory.poissonMeasure_real_singleton μ n

theorem OMA.W233.rec (μ : NNReal) (n : ℕ) :
    ((n : ℝ) + 1) * OMA.S_mo_318829.poissonMass μ (n + 1) =
      (μ : ℝ) * OMA.S_mo_318829.poissonMass μ n := by
  rw [OMA.W233.pm, OMA.W233.pm, Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_318829.main := by
  intro μ₁ μ₂ h1 h2 r
  have ha : ∀ n, 0 ≤ OMA.S_mo_318829.poissonMass μ₁ n := fun n => by
    rw [OMA.W233.pm]; positivity
  have hb : ∀ n, 0 ≤ OMA.S_mo_318829.poissonMass μ₂ n := fun n => by
    rw [OMA.W233.pm]; positivity
  have sa : Summable (OMA.S_mo_318829.poissonMass μ₁) := by
    have := (ProbabilityTheory.hasSum_one_poissonMeasure μ₁).summable
    refine this.congr fun n => ?_
    rw [OMA.W233.pm]
  have sb : Summable (OMA.S_mo_318829.poissonMass μ₂) := by
    have := (ProbabilityTheory.hasSum_one_poissonMeasure μ₂).summable
    refine this.congr fun n => ?_
    rw [OMA.W233.pm]
  have core := OMA.W233.core _ _ _ _ ha hb sa sb (OMA.W233.rec μ₁) (OMA.W233.rec μ₂)
  have hr2 : r ^ 2 = (μ₁ : ℝ) * μ₂ := Real.sq_sqrt (by positivity)
  have hE : Real.exp (-((μ₁ : ℝ) + μ₂)) = Real.exp (-(μ₁ : ℝ)) * Real.exp (-(μ₂ : ℝ)) := by
    rw [neg_add, Real.exp_add]
  have b0 : (μ₂ : ℝ) * ∑' y, OMA.S_mo_318829.poissonMass μ₁ y * OMA.S_mo_318829.poissonMass μ₂ y
      = Real.exp (-((μ₁ : ℝ) + μ₂)) * ((μ₂ : ℝ) * OMA.S_mo_318829.besselI 0 (2 * r)) := by
    unfold OMA.S_mo_318829.besselI
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [OMA.W233.pm, OMA.W233.pm, hE]
    have e : (2 * r / 2) ^ (2 * y + 0) = ((μ₁ : ℝ) * μ₂) ^ y := by
      rw [add_zero, pow_mul, ← hr2]; congr 1; ring
    rw [e, add_zero, mul_pow]
    have : (y.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have b1 : (μ₂ : ℝ) * ∑' y, OMA.S_mo_318829.poissonMass μ₁ (y + 1) *
      OMA.S_mo_318829.poissonMass μ₂ y
      = Real.exp (-((μ₁ : ℝ) + μ₂)) * (r * OMA.S_mo_318829.besselI 1 (2 * r)) := by
    unfold OMA.S_mo_318829.besselI
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [OMA.W233.pm, OMA.W233.pm, hE]
    have e : r * (2 * r / 2) ^ (2 * y + 1) = ((μ₁ : ℝ) * μ₂) ^ (y + 1) := by
      rw [← hr2, ← pow_mul]; ring
    have e2 : r * ((2 * r / 2) ^ (2 * y + 1) / ((y.factorial : ℝ) * ((y + 1).factorial : ℝ)))
        = ((μ₁ : ℝ) * μ₂) ^ (y + 1) / ((y.factorial : ℝ) * ((y + 1).factorial : ℝ)) := by
      rw [← e]; ring
    rw [e2, mul_pow]
    have : (y.factorial : ℝ) ≠ 0 := by positivity
    have : ((y + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  show (∑' k : ℕ, (k : ℝ) * OMA.S_mo_318829.skellamMass μ₁ μ₂ k) =
      ((μ₁ : ℝ) - (μ₂ : ℝ)) * OMA.S_mo_318829.nonnegativeMass μ₁ μ₂ +
        Real.exp (-((μ₁ : ℝ) + μ₂)) * ((μ₂ : ℝ) * OMA.S_mo_318829.besselI 0 (2 * r)
          + r * OMA.S_mo_318829.besselI 1 (2 * r))
  unfold OMA.S_mo_318829.nonnegativeMass OMA.S_mo_318829.skellamMass
  rw [core, b0, b1]
  ring
