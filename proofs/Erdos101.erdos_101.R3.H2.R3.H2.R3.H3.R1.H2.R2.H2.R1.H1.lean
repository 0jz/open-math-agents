import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1

/-!
# The triangle degree bound for coefficients at most six

Counting three-element subsets through a fixed vertex bounds the second moment
of the good-triangle degrees.
-/

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R1.H2.R2.H2.R1
-- Credit: @asieke
-- H1 := ∀ c C : ℕ, 0 < c → c ≤ 6 →     ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →       NonCollinearFor 5 (T : Set ℝ²) →       (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤         (linesWithPointsFor 2 (T : Set ℝ²)).ncard) →       B ⊆ T → B.card ^ 2 ≤ C * T.card →       K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →       ∀ W : ℝ² → Finset ℝ²,         (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,           W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧           line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →         (T \ B).card ≤ B.card ^ 4 →         let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>           ¬ Collinear ℝ (s : Set ℝ²) ∧           ∀ x ∈ s, ∀ y ∈ s, x ≠ y →             line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧             (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧             (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →               p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))         c ^ 2 * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2 < 9 * T.card ^ 5

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.H1 := by
  classical
  intro c C _ hc
  refine ⟨0, 5, ?_⟩
  intro T B hT _ _ _ _ _ W _ _ triangles
  let degree := fun v => (triangles.filter fun s => v ∈ s).card
  change c ^ 2 * (∑ v ∈ T \ B, degree v ^ 2) < 9 * T.card ^ 5
  have hsubset : triangles ⊆ T.powersetCard 3 :=
    (Finset.filter_subset _ _).trans (Finset.powersetCard_mono Finset.sdiff_subset)
  have hchoose (m : ℕ) : 2 * m.choose 2 ≤ m ^ 2 := by
    rw [Nat.choose_two_right]
    calc
      2 * (m * (m - 1) / 2) ≤ m * (m - 1) := by
        rw [Nat.mul_comm 2]
        exact Nat.div_mul_le_self _ _
      _ ≤ m ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hdegree (v) (hv : v ∈ T \ B) : 2 * degree v ≤ (T.card - 1) ^ 2 := by
    have hvT : ({v} : Finset _) ⊆ T :=
      Finset.singleton_subset_iff.mpr (Finset.sdiff_subset hv)
    have hcount : degree v ≤ ((T.powersetCard 3).filter fun s => {v} ⊆ s).card := by
      apply Finset.card_le_card
      intro s hs
      obtain ⟨hs, hvs⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hsubset hs, Finset.singleton_subset_iff.mpr hvs⟩
    rw [Finset.card_filter_powersetCard_subset {v} T 3 hvT (by simp),
      Finset.card_singleton] at hcount
    exact (Nat.mul_le_mul_left 2 hcount).trans (hchoose (T.card - 1))
  have hsum : 4 * (∑ v ∈ T \ B, degree v ^ 2) ≤ T.card * (T.card - 1) ^ 4 := by
    rw [Finset.mul_sum]
    calc
      (∑ v ∈ T \ B, 4 * degree v ^ 2) ≤ ∑ _v ∈ T \ B, (T.card - 1) ^ 4 := by
        apply Finset.sum_le_sum
        intro v hv
        calc
          4 * degree v ^ 2 = (2 * degree v) ^ 2 := by ring
          _ ≤ ((T.card - 1) ^ 2) ^ 2 := Nat.pow_le_pow_left (hdegree v hv) 2
          _ = (T.card - 1) ^ 4 := by ring
      _ = (T \ B).card * (T.card - 1) ^ 4 := Finset.sum_const_nat fun _ _ => rfl
      _ ≤ T.card * (T.card - 1) ^ 4 :=
        Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
  have hstrict : T.card * (T.card - 1) ^ 4 < T.card ^ 5 := by
    have hn : 0 < T.card := by omega
    have hpred : T.card - 1 < T.card := by omega
    calc
      T.card * (T.card - 1) ^ 4 < T.card * T.card ^ 4 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpred (by decide)) hn
      _ = T.card ^ 5 := by ring
  have hcoef : c ^ 2 ≤ 36 := Nat.pow_le_pow_left hc 2
  calc
    c ^ 2 * (∑ v ∈ T \ B, degree v ^ 2) ≤ 36 * (∑ v ∈ T \ B, degree v ^ 2) :=
      Nat.mul_le_mul_right _ hcoef
    _ = 9 * (4 * (∑ v ∈ T \ B, degree v ^ 2)) := by ring
    _ < 9 * T.card ^ 5 :=
      Nat.mul_lt_mul_of_pos_left (hsum.trans_lt hstrict) (by decide)

