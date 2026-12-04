import OMAStatements.S_arxiv_1909_06707

open OMA.S_arxiv_1909_06707

private lemma sq_sqrt_two : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma inv_sqrt_two_pow_four : (1 / Real.sqrt 2) ^ 4 = 1 / 4 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := sq_sqrt_two
  have h4 : (Real.sqrt 2) ^ 4 = 4 := by
    calc
      (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [h2]
      _ = 4 := by norm_num
  rw [div_pow, one_pow, h4]

private lemma inv_sqrt_two_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
  rw [div_pow, one_pow, sq_sqrt_two]

private lemma part1_f :
    {x | f1 x = 0} = {![1 / Real.sqrt 2, 1 / Real.sqrt 2], ![-(1 / Real.sqrt 2), -(1 / Real.sqrt 2)]} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    dsimp only [f1] at hx
    have hdecomp : (x 0 ^ 2 - x 1 ^ 2) ^ 2 + (1 / 2) * (1 - 2 * x 0 * x 1) ^ 2 = 0 := by
      linarith
    have hsq1 : x 0 ^ 2 = x 1 ^ 2 := by nlinarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2), sq_nonneg (1 - 2 * x 0 * x 1)]
    have hprod : 2 * x 0 * x 1 = 1 := by nlinarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2), sq_nonneg (1 - 2 * x 0 * x 1)]
    have hsame : x 0 = x 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq1 with h | h
      · exact h
      · rw [h] at hprod
        nlinarith [sq_nonneg (x 1)]
    rw [hsame] at hprod
    have hx1_sq : x 1 ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      rw [inv_sqrt_two_sq]
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx1_sq with h1 | h1
    · left
      ext i
      fin_cases i <;> simp [hsame, h1]
    · right
      ext i
      fin_cases i <;> simp [hsame, h1]
  · rintro (rfl | rfl) <;>
    · dsimp only [f1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        neg_pow_two, even_two, neg_mul, mul_neg, neg_neg]
      have h4 : (-(1 / Real.sqrt 2)) ^ 4 = 1 / 4 := by
        rw [show (-(1 / Real.sqrt 2)) ^ 4 = (1 / Real.sqrt 2) ^ 4 by ring]
        exact inv_sqrt_two_pow_four
      have h2 := inv_sqrt_two_sq
      have h4' := inv_sqrt_two_pow_four
      linarith [show (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / Real.sqrt 2) ^ 2 by ring]

private lemma part1_g :
    {x | x ≠ 0 ∧ g1 x = 0} =
      cone {![1, 1 / Real.sqrt 2, 1 / Real.sqrt 2], ![1, -(1 / Real.sqrt 2), -(1 / Real.sqrt 2)]} := by
  ext x
  simp only [Set.mem_setOf_eq, cone, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hne, hg⟩
    dsimp only [g1] at hg
    have hdecomp : (x 1 ^ 2 - x 2 ^ 2) ^ 2 + (1 / 2) * (x 0 ^ 2 - 2 * x 1 * x 2) ^ 2 = 0 := by
      linarith
    have hsq : x 1 ^ 2 = x 2 ^ 2 := by
      nlinarith [sq_nonneg (x 1 ^ 2 - x 2 ^ 2), sq_nonneg (x 0 ^ 2 - 2 * x 1 * x 2)]
    have hprod : 2 * x 1 * x 2 = x 0 ^ 2 := by
      nlinarith [sq_nonneg (x 1 ^ 2 - x 2 ^ 2), sq_nonneg (x 0 ^ 2 - 2 * x 1 * x 2)]
    have hsame : x 1 = x 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact h
      · rw [h] at hprod
        have hx20 : x 2 = 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 0)]
        rw [hx20, neg_zero] at h
        rw [h, hx20]
    have hx0_ne : x 0 ≠ 0 := by
      intro hx0
      rw [hx0, hsame] at hprod
      have hx20 : x 2 = 0 := by nlinarith [sq_nonneg (x 2)]
      apply hne
      ext i
      fin_cases i <;> simp [hx0, hsame, hx20]
    rw [hsame] at hprod
    have hratio : (x 2 / x 0) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      rw [inv_sqrt_two_sq, div_pow]
      have hx0sq : x 0 ^ 2 ≠ 0 := pow_ne_zero 2 hx0_ne
      field_simp [hx0sq]
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hratio with h | h
    · refine ⟨x 0, hx0_ne, ![1, 1 / Real.sqrt 2, 1 / Real.sqrt 2], Or.inl rfl, ?_⟩
      have hx2 : x 2 = x 0 * (1 / Real.sqrt 2) := by
        rw [← h, mul_div_cancel₀ _ hx0_ne]
      ext i
      fin_cases i <;> simp [hsame, hx2]
    · refine ⟨x 0, hx0_ne, ![1, -(1 / Real.sqrt 2), -(1 / Real.sqrt 2)], Or.inr rfl, ?_⟩
      have hx2 : x 2 = x 0 * -(1 / Real.sqrt 2) := by
        rw [← h, mul_div_cancel₀ _ hx0_ne]
      ext i
      fin_cases i <;> simp [hsame, hx2]
  · rintro ⟨t, ht, p, (rfl | rfl), rfl⟩
    · refine ⟨?_, ?_⟩
      · intro h0
        have := congrFun h0 0
        simp [ht] at this
      · dsimp only [g1]
        have hx0 : (t • (![1, 1 / Real.sqrt 2, 1 / Real.sqrt 2] : Fin 3 → ℝ)) 0 = t := by simp
        have hx1 : (t • (![1, 1 / Real.sqrt 2, 1 / Real.sqrt 2] : Fin 3 → ℝ)) 1 = t * (1 / Real.sqrt 2) := by simp
        have hx2 : (t • (![1, 1 / Real.sqrt 2, 1 / Real.sqrt 2] : Fin 3 → ℝ)) 2 = t * (1 / Real.sqrt 2) := by simp
        rw [hx0, hx1, hx2]
        have h2 := inv_sqrt_two_sq
        have h4 := inv_sqrt_two_pow_four
        have heq1 : (t * (1 / Real.sqrt 2)) ^ 4 = t ^ 4 * (1 / 4) := by
          rw [mul_pow, h4]
        have heq3 : 2 * (t * (1 / Real.sqrt 2)) * (t * (1 / Real.sqrt 2)) * t ^ 2 = t ^ 4 := by
          calc
            2 * (t * (1 / Real.sqrt 2)) * (t * (1 / Real.sqrt 2)) * t ^ 2
                = 2 * t ^ 4 * (1 / Real.sqrt 2) ^ 2 := by ring
            _ = 2 * t ^ 4 * (1 / 2) := by rw [h2]
            _ = t ^ 4 := by ring
        rw [heq1, heq3]
        ring
    · refine ⟨?_, ?_⟩
      · intro h0
        have := congrFun h0 0
        simp [ht] at this
      · dsimp only [g1]
        have hx0 : (t • (![1, -(1 / Real.sqrt 2), -(1 / Real.sqrt 2)] : Fin 3 → ℝ)) 0 = t := by simp
        have hx1 : (t • (![1, -(1 / Real.sqrt 2), -(1 / Real.sqrt 2)] : Fin 3 → ℝ)) 1 = t * -(1 / Real.sqrt 2) := by simp
        have hx2 : (t • (![1, -(1 / Real.sqrt 2), -(1 / Real.sqrt 2)] : Fin 3 → ℝ)) 2 = t * -(1 / Real.sqrt 2) := by simp
        rw [hx0, hx1, hx2]
        have h2 := inv_sqrt_two_sq
        have h4 := inv_sqrt_two_pow_four
        have heq2 : (t * -(1 / Real.sqrt 2)) ^ 4 = t ^ 4 * (1 / 4) := by
          rw [mul_pow, show (-(1 / Real.sqrt 2)) ^ 4 = (1 / Real.sqrt 2) ^ 4 by ring, h4]
        have heq4 : 2 * (t * -(1 / Real.sqrt 2)) * (t * -(1 / Real.sqrt 2)) * t ^ 2 = t ^ 4 := by
          calc
            2 * (t * -(1 / Real.sqrt 2)) * (t * -(1 / Real.sqrt 2)) * t ^ 2
                = 2 * t ^ 4 * (1 / Real.sqrt 2) ^ 2 := by ring
            _ = 2 * t ^ 4 * (1 / 2) := by rw [h2]
            _ = t ^ 4 := by ring
        rw [heq2, heq4]
        ring

private lemma part2_f :
    {x | f2 x = 0} = {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    dsimp only [f2] at hx
    have h6 : 3 * x 0 ^ 2 * (x 1 ^ 2 - 1) ^ 2 + (x 0 ^ 2 - 1) ^ 2 * (x 0 ^ 2 + 2) = 0 := by
      linarith
    have hterm1 : 0 ≤ 3 * x 0 ^ 2 * (x 1 ^ 2 - 1) ^ 2 := by positivity
    have hterm2 : 0 ≤ (x 0 ^ 2 - 1) ^ 2 * (x 0 ^ 2 + 2) := by positivity
    have hx0_sq : x 0 ^ 2 = 1 := by
      have : (x 0 ^ 2 - 1) ^ 2 * (x 0 ^ 2 + 2) = 0 := by linarith
      have hpos : 0 < x 0 ^ 2 + 2 := by positivity
      have hsq : (x 0 ^ 2 - 1) ^ 2 = 0 := by nlinarith
      nlinarith
    have hx1_sq : x 1 ^ 2 = 1 := by
      have : 3 * x 0 ^ 2 * (x 1 ^ 2 - 1) ^ 2 = 0 := by linarith
      rw [hx0_sq] at this
      nlinarith
    rcases sq_eq_one_iff.mp hx0_sq with h0 | h0 <;>
    rcases sq_eq_one_iff.mp hx1_sq with h1 | h1
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · rintro (rfl | rfl | rfl | rfl) <;>
    · dsimp only [f2]
      norm_num

private lemma part2_g :
    {x | x ≠ 0 ∧ g2 x = 0} =
      cone {![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1], ![0, 0, 1]} := by
  ext x
  simp only [Set.mem_setOf_eq, cone, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hne, hg⟩
    dsimp only [g2] at hg
    have h6 : 3 * x 1 ^ 2 * (x 2 ^ 2 - x 0 ^ 2) ^ 2 +
        (x 1 ^ 2 - x 0 ^ 2) ^ 2 * (x 1 ^ 2 + 2 * x 0 ^ 2) = 0 := by
      linarith
    have hterm1 : 0 ≤ 3 * x 1 ^ 2 * (x 2 ^ 2 - x 0 ^ 2) ^ 2 := by positivity
    have hterm2 : 0 ≤ (x 1 ^ 2 - x 0 ^ 2) ^ 2 * (x 1 ^ 2 + 2 * x 0 ^ 2) := by positivity
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 = 0 := by
        rw [hx1] at h6
        have : 2 * x 0 ^ 6 = 0 := by linarith
        have : (x 0 ^ 3) ^ 2 = 0 := by linarith
        have : x 0 ^ 3 = 0 := sq_eq_zero_iff.mp this
        exact eq_zero_of_pow_eq_zero this
      have hx2 : x 2 ≠ 0 := by
        intro h2
        apply hne
        ext i
        fin_cases i <;> simp [hx0, hx1, h2]
      refine ⟨x 2, hx2, ![0, 0, 1], Or.inr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
      ext i
      fin_cases i <;> simp [hx0, hx1]
    · have hpos : 0 < x 1 ^ 2 + 2 * x 0 ^ 2 := by
        have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
        positivity
      have hx1_sq : x 1 ^ 2 = x 0 ^ 2 := by
        have : (x 1 ^ 2 - x 0 ^ 2) ^ 2 * (x 1 ^ 2 + 2 * x 0 ^ 2) = 0 := by linarith
        have : (x 1 ^ 2 - x 0 ^ 2) ^ 2 = 0 := by nlinarith
        nlinarith
      have hx2_sq : x 2 ^ 2 = x 0 ^ 2 := by
        have : 3 * x 1 ^ 2 * (x 2 ^ 2 - x 0 ^ 2) ^ 2 = 0 := by linarith
        have hpos1 : 0 < 3 * x 1 ^ 2 := by
          have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
          positivity
        have : (x 2 ^ 2 - x 0 ^ 2) ^ 2 = 0 := by nlinarith
        nlinarith
      have hx0 : x 0 ≠ 0 := by
        intro h0
        rw [h0] at hx1_sq
        exact hx1 (sq_eq_zero_iff.mp (by simpa using hx1_sq))
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx1_sq with h1 | h1 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2_sq with h2 | h2
      · refine ⟨x 0, hx0, ![1, 1, 1], Or.inl rfl, ?_⟩
        ext i; fin_cases i <;> simp [h1, h2]
      · refine ⟨x 0, hx0, ![1, 1, -1], Or.inr (Or.inl rfl), ?_⟩
        ext i; fin_cases i <;> simp [h1, h2]
      · refine ⟨x 0, hx0, ![1, -1, 1], Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        ext i; fin_cases i <;> simp [h1, h2]
      · refine ⟨x 0, hx0, ![1, -1, -1], Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
        ext i; fin_cases i <;> simp [h1, h2]
  · rintro ⟨t, ht, p, (rfl | rfl | rfl | rfl | rfl), rfl⟩
    · refine ⟨fun h => ht (by simpa using congrFun h 0), ?_⟩
      dsimp only [g2]; simp; ring
    · refine ⟨fun h => ht (by simpa using congrFun h 0), ?_⟩
      dsimp only [g2]; simp; ring
    · refine ⟨fun h => ht (by simpa using congrFun h 0), ?_⟩
      dsimp only [g2]; simp; ring
    · refine ⟨fun h => ht (by simpa using congrFun h 0), ?_⟩
      dsimp only [g2]; simp; ring
    · refine ⟨fun h => ht (by simpa using congrFun h 2), ?_⟩
      dsimp only [g2]; simp

private lemma part3_f :
    {x | f3 x = 0} = {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    dsimp only [f3] at hx
    let d : ℝ := |x 0 * x 1|
    have hd_nn : 0 ≤ d := abs_nonneg _
    have hd_sq : d ^ 2 = x 0 ^ 2 * x 1 ^ 2 := by
      dsimp only [d]
      rw [sq_abs, mul_pow]
    have hmul : |x 0| * |x 1| = d := by
      dsimp only [d]
      rw [← abs_mul]
    have hdecomp : x 0 ^ 2 * x 1 ^ 2 * (|x 0| - |x 1|) ^ 2 + (1 - d) ^ 2 * (1 + 2 * d) = 0 := by
      have h1 : (|x 0| - |x 1|) ^ 2 = x 0 ^ 2 - 2 * d + x 1 ^ 2 := by
        nlinarith [sq_abs (x 0), sq_abs (x 1), hmul]
      have h2 : x 0 ^ 2 * x 1 ^ 2 * (x 0 ^ 2 - 2 * d + x 1 ^ 2) + (1 - d) ^ 2 * (1 + 2 * d) =
          1 + x 0 ^ 4 * x 1 ^ 2 + x 0 ^ 2 * x 1 ^ 4 - 3 * d ^ 2 + 2 * d * (d ^ 2 - x 0 ^ 2 * x 1 ^ 2) := by
        ring
      rw [h1, h2, hd_sq]
      linarith
    have ht1 : 0 ≤ x 0 ^ 2 * x 1 ^ 2 * (|x 0| - |x 1|) ^ 2 := by positivity
    have ht2 : 0 ≤ (1 - d) ^ 2 * (1 + 2 * d) := by positivity
    have hd1 : d = 1 := by
      have : (1 - d) ^ 2 * (1 + 2 * d) = 0 := by linarith
      have : (1 - d) ^ 2 = 0 := by nlinarith
      nlinarith
    have hx_eq : |x 0| = |x 1| := by
      have hprod : x 0 ^ 2 * x 1 ^ 2 = 1 := by rw [← hd_sq, hd1]; norm_num
      have : x 0 ^ 2 * x 1 ^ 2 * (|x 0| - |x 1|) ^ 2 = 0 := by linarith
      rw [hprod] at this
      nlinarith
    have hx0_sq : x 0 ^ 2 = 1 := by
      have h1 : |x 0| * |x 0| = 1 := by
        calc
          |x 0| * |x 0| = |x 0| * |x 1| := by rw [hx_eq]
          _ = d := hmul
          _ = 1 := hd1
      nlinarith [sq_abs (x 0)]
    have hx1_sq : x 1 ^ 2 = 1 := by
      nlinarith [sq_abs (x 0), sq_abs (x 1), hx_eq, hx0_sq]
    rcases sq_eq_one_iff.mp hx0_sq with h0 | h0 <;>
    rcases sq_eq_one_iff.mp hx1_sq with h1 | h1
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · rintro (rfl | rfl | rfl | rfl) <;>
    · dsimp only [f3]
      norm_num

private lemma part3_g :
    {x | x ≠ 0 ∧ g3 x = 0} =
      cone {![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1], ![0, 1, 0], ![0, 0, 1]} := by
  ext x
  simp only [Set.mem_setOf_eq, cone, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hne, hg⟩
    dsimp only [g3] at hg
    let d : ℝ := |x 1 * x 2|
    have hd_nn : 0 ≤ d := abs_nonneg _
    have hd_sq : d ^ 2 = x 1 ^ 2 * x 2 ^ 2 := by
      dsimp only [d]
      rw [sq_abs, mul_pow]
    have hmul : |x 1| * |x 2| = d := by
      dsimp only [d]
      rw [← abs_mul]
    have hdecomp : x 1 ^ 2 * x 2 ^ 2 * (|x 1| - |x 2|) ^ 2 +
        (x 0 ^ 2 - d) ^ 2 * (x 0 ^ 2 + 2 * d) = 0 := by
      have h1 : (|x 1| - |x 2|) ^ 2 = x 1 ^ 2 - 2 * d + x 2 ^ 2 := by
        nlinarith [sq_abs (x 1), sq_abs (x 2), hmul]
      have h2 : x 1 ^ 2 * x 2 ^ 2 * (x 1 ^ 2 - 2 * d + x 2 ^ 2) +
          (x 0 ^ 2 - d) ^ 2 * (x 0 ^ 2 + 2 * d) =
          x 0 ^ 6 + x 1 ^ 4 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 4 - 3 * x 0 ^ 2 * d ^ 2 +
            2 * d * (d ^ 2 - x 1 ^ 2 * x 2 ^ 2) := by
        ring
      rw [h1, h2, hd_sq]
      linarith
    have ht1 : 0 ≤ x 1 ^ 2 * x 2 ^ 2 * (|x 1| - |x 2|) ^ 2 := by positivity
    have ht2 : 0 ≤ (x 0 ^ 2 - d) ^ 2 * (x 0 ^ 2 + 2 * d) := by positivity
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 = 0 := by
        rw [hx1] at hg
        have : (x 0 ^ 3) ^ 2 = 0 := by linarith
        exact eq_zero_of_pow_eq_zero (sq_eq_zero_iff.mp this)
      have hx2 : x 2 ≠ 0 := by
        intro h2
        apply hne
        ext i; fin_cases i <;> simp [hx0, hx1, h2]
      refine ⟨x 2, hx2, ![0, 0, 1], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), ?_⟩
      ext i; fin_cases i <;> simp [hx0, hx1]
    by_cases hx2 : x 2 = 0
    · have hx0 : x 0 = 0 := by
        rw [hx2] at hg
        have : (x 0 ^ 3) ^ 2 = 0 := by linarith
        exact eq_zero_of_pow_eq_zero (sq_eq_zero_iff.mp this)
      refine ⟨x 1, hx1, ![0, 1, 0], Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
      ext i; fin_cases i <;> simp [hx0, hx2]
    · have hd_pos : 0 < d := abs_pos.mpr (mul_ne_zero hx1 hx2)
      have hpos : 0 < x 0 ^ 2 + 2 * d := by positivity
      have hx0_sq : x 0 ^ 2 = d := by
        have : (x 0 ^ 2 - d) ^ 2 * (x 0 ^ 2 + 2 * d) = 0 := by linarith
        have : (x 0 ^ 2 - d) ^ 2 = 0 := by nlinarith
        nlinarith
      have hprod_pos : 0 < x 1 ^ 2 * x 2 ^ 2 := mul_pos (sq_pos_of_ne_zero hx1) (sq_pos_of_ne_zero hx2)
      have habs_eq : |x 1| = |x 2| := by
        have : x 1 ^ 2 * x 2 ^ 2 * (|x 1| - |x 2|) ^ 2 = 0 := by linarith
        have : (|x 1| - |x 2|) ^ 2 = 0 := by nlinarith
        nlinarith
      have hx1_sq : x 1 ^ 2 = x 0 ^ 2 := by
        have h1 : |x 1| ^ 2 = d := by
          calc
            |x 1| ^ 2 = |x 1| * |x 2| := by rw [habs_eq, sq]
            _ = d := hmul
        rw [sq_abs] at h1
        linarith
      have hx2_sq : x 2 ^ 2 = x 0 ^ 2 := by
        have : x 1 ^ 2 = x 2 ^ 2 := by nlinarith [sq_abs (x 1), sq_abs (x 2), habs_eq]
        linarith
      have hx0 : x 0 ≠ 0 := by
        intro h0
        rw [h0] at hx0_sq
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx1_sq with h1 | h1 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2_sq with h2 | h2
      · refine ⟨x 0, hx0, ![1, 1, 1], Or.inl rfl, ?_⟩
        ext i; fin_cases i <;> simp [h1, h2]
      · refine ⟨x 0, hx0, ![1, 1, -1], Or.inr (Or.inl rfl), ?_⟩
        ext i; fin_cases i <;> simp [h1, h2]
      · refine ⟨x 0, hx0, ![1, -1, 1], Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        ext i; fin_cases i <;> simp [h1, h2]
      · refine ⟨x 0, hx0, ![1, -1, -1], Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
        ext i; fin_cases i <;> simp [h1, h2]
  · rintro ⟨t, ht, p, (rfl | rfl | rfl | rfl | rfl | rfl), rfl⟩
    · refine ⟨fun h => ht (by simpa using congrFun h 0), ?_⟩
      dsimp only [g3]; simp; ring
    · refine ⟨fun h => ht (by simpa using congrFun h 0), ?_⟩
      dsimp only [g3]; simp; ring
    · refine ⟨fun h => ht (by simpa using congrFun h 0), ?_⟩
      dsimp only [g3]; simp; ring
    · refine ⟨fun h => ht (by simpa using congrFun h 0), ?_⟩
      dsimp only [g3]; simp; ring
    · refine ⟨fun h => ht (by simpa using congrFun h 1), ?_⟩
      dsimp only [g3]; simp
    · refine ⟨fun h => ht (by simpa using congrFun h 2), ?_⟩
      dsimp only [g3]; simp

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_06707.main :=
  ⟨⟨part1_f, part1_g⟩, ⟨part2_f, part2_g⟩, ⟨part3_f, part3_g⟩⟩
