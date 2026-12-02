import OMAStatements.S_arxiv_2203_11037
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11037.main := by
  intro w Z hw hZ11 hout hrec
  have hpos : ∀ N n m : ℕ, n + m = N → 1 ≤ m → m ≤ n → 0 < Z n m := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro n m hN hm hmn
      by_cases h11 : (n, m) = (1, 1)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h11
        exact hZ11
      · rw [hrec n m hm hmn h11]
        apply mul_pos (hw n m)
        have hnn1 : 0 ≤ Z (n - 1) m := by
          by_cases hc : 1 ≤ m ∧ m ≤ n - 1
          · exact (ih (n - 1 + m) (by omega) (n - 1) m rfl hc.1 hc.2).le
          · exact (hout (n - 1) m hc).ge
        have hnn2 : 0 ≤ Z n (m - 1) := by
          by_cases hc : 1 ≤ m - 1 ∧ m - 1 ≤ n
          · exact (ih (n + (m - 1)) (by omega) n (m - 1) rfl hc.1 hc.2).le
          · exact (hout n (m - 1) hc).ge
        by_cases hlt : m < n
        · have h1 : 0 < Z (n - 1) m := ih (n - 1 + m) (by omega) (n - 1) m rfl hm (by omega)
          linarith
        · have hm2 : 2 ≤ m := by
            by_contra hcon
            exact h11 (by rw [show n = 1 by omega, show m = 1 by omega])
          have h1 : 0 < Z n (m - 1) := ih (n + (m - 1)) (by omega) n (m - 1) rfl (by omega) (by omega)
          linarith
  have hpos' : ∀ n m : ℕ, 1 ≤ m → m ≤ n → 0 < Z n m := fun n m hm hmn => hpos (n + m) n m rfl hm hmn
  refine ⟨hpos', ?_, ?_⟩
  · intro n m hm hmn
    have h1 : Z (n - 1) m ≠ 0 := ne_of_gt (hpos' (n - 1) m (by omega) (by omega))
    have h2 : Z n (m - 1) ≠ 0 := ne_of_gt (hpos' n (m - 1) (by omega) (by omega))
    have h3 : Z (n - 1) (m - 1) ≠ 0 := ne_of_gt (hpos' (n - 1) (m - 1) (by omega) (by omega))
    have hr := hrec n m (by omega) (by omega) (by
      intro h
      have h4 := (Prod.mk.inj h).2
      omega)
    unfold OMA.S_arxiv_2203_11037.U OMA.S_arxiv_2203_11037.V
    rw [hr]
    constructor
    · field_simp
    · field_simp
      ring
  · have hZ0 : ∀ n, Z n 0 = 0 := fun n => hout n 0 (by omega)
    have hcol1 : ∀ n, 2 ≤ n → Z n 1 = w n 1 * Z (n - 1) 1 := by
      intro n hn
      rw [hrec n 1 le_rfl (by omega) (by
        intro h
        have h4 := (Prod.mk.inj h).1
        omega)]
      have e : (1 : ℕ) - 1 = 0 := rfl
      rw [e, hZ0, add_zero]
    have hA : ∀ l, 2 ≤ l → Z l 1 = Z 2 1 * ∏ i ∈ Finset.Icc 3 l, w i 1 := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => rw [Finset.Icc_eq_empty (by norm_num), Finset.prod_empty, mul_one]
      | succ l hl ih =>
        rw [hcol1 (l + 1) (by omega), Nat.add_sub_cancel, ih, Finset.prod_Icc_succ_top (by omega)]
        ring
    have hZ22 : Z 2 2 = w 2 2 * Z 2 1 := by
      rw [hrec 2 2 (by norm_num) le_rfl (by
        intro h
        have h4 := (Prod.mk.inj h).1
        omega)]
      simp [hout 1 2 (by omega)]
    have hrow2 : ∀ k : ℕ, Z (k + 2 + 1) 2 = w (k + 2 + 1) 2 * (Z (k + 2) 2 + Z (k + 2 + 1) 1) := by
      intro k
      rw [hrec (k + 2 + 1) 2 (by norm_num) (by omega) (by
        intro h
        have h4 := (Prod.mk.inj h).1
        omega)]
      have e : (2 : ℕ) - 1 = 1 := rfl
      rw [Nat.add_sub_cancel, e]
    have hB : ∀ k : ℕ, Z (k + 2) 2
        = ∑ l ∈ Finset.Icc 2 (k + 2), Z l 1 * ∏ j ∈ Finset.Icc l (k + 2), w j 2 := by
      intro k
      induction k with
      | zero =>
        simp only [zero_add]
        rw [Finset.Icc_self, Finset.sum_singleton, Finset.Icc_self, Finset.prod_singleton, hZ22]
        ring
      | succ k ih =>
        have e : k + 1 + 2 = k + 2 + 1 := by ring
        rw [e, Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.prod_singleton]
        have hs : ∑ l ∈ Finset.Icc 2 (k + 2), Z l 1 * ∏ j ∈ Finset.Icc l (k + 2 + 1), w j 2
            = (∑ l ∈ Finset.Icc 2 (k + 2), Z l 1 * ∏ j ∈ Finset.Icc l (k + 2), w j 2)
              * w (k + 2 + 1) 2 := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro l hl
          have hl2 := (Finset.mem_Icc.mp hl).2
          rw [Finset.prod_Icc_succ_top (by omega)]
          ring
        rw [hs, ← ih, hrow2 k]
        ring
    intro k
    have hZ21 : Z 2 1 ≠ 0 := ne_of_gt (hpos' 2 1 (by norm_num) (by norm_num))
    have hw22 : w 2 2 ≠ 0 := ne_of_gt (hw 2 2)
    rw [show 2 + k = k + 2 by ring, hB k, hZ22, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l hl
    rw [hA l (Finset.mem_Icc.mp hl).1]
    field_simp
