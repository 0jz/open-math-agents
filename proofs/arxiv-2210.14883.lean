import OMAStatements.S_arxiv_2210_14883

open OMA.S_arxiv_2210_14883

private lemma e12_one {K : Type*} [Field K] {n : ℕ} :
    e12 (1 : Mat2 K n) = (1 : Mat3 K n) := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [e12, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> by_cases h3 : i3 = j3 <;> simp [h1, h2, h3]

private lemma e23_one {K : Type*} [Field K] {n : ℕ} :
    e23 (1 : Mat2 K n) = (1 : Mat3 K n) := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [e23, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> by_cases h3 : i3 = j3 <;> simp [h1, h2, h3]

private lemma e12_mul {K : Type*} [Field K] {n : ℕ} (a b : Mat2 K n) :
    e12 (a * b) = e12 a * e12 b := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [e12, Matrix.of_apply, Matrix.mul_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  by_cases h3 : i3 = j3
  · subst h3
    simp only [↓reduceIte, mul_one]
    refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
    rw [Finset.sum_eq_single i3]
    · simp
    · intro k3 _ hk3
      have hne : i3 ≠ k3 := Ne.symm hk3
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ i3) hmem
  · simp only [h3, ↓reduceIte, mul_zero]
    symm
    refine Finset.sum_eq_zero fun k1 _ => Finset.sum_eq_zero fun k2 _ =>
      Finset.sum_eq_zero fun k3 _ => ?_
    by_cases hik : i3 = k3
    · subst hik
      simp [h3]
    · simp [hik]

private lemma e23_mul {K : Type*} [Field K] {n : ℕ} (a b : Mat2 K n) :
    e23 (a * b) = e23 a * e23 b := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  simp only [e23, Matrix.of_apply, Matrix.mul_apply, Matrix.one_apply]
  by_cases h1 : i1 = j1
  · subst h1
    simp only [↓reduceIte, one_mul]
    symm
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i1]
    · simp
    · intro k1 _ hk1
      have hne : i1 ≠ k1 := Ne.symm hk1
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ i1) hmem
  · simp only [h1, ↓reduceIte, zero_mul]
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun k1 _ => ?_
    by_cases hik : i1 = k1
    · subst hik
      simp [h1]
    · simp [hik]

private lemma e12_mul_inv {K : Type*} [Field K] {n : ℕ} (u : (Mat2 K n)ˣ) :
    e12 (u : Mat2 K n) * e12 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 1 := by
  rw [← e12_mul, Units.mul_inv, e12_one]

private lemma e12_inv_mul {K : Type*} [Field K] {n : ℕ} (u : (Mat2 K n)ˣ) :
    e12 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e12 (u : Mat2 K n) = 1 := by
  rw [← e12_mul, Units.inv_mul, e12_one]

private lemma e23_mul_inv {K : Type*} [Field K] {n : ℕ} (u : (Mat2 K n)ˣ) :
    e23 (u : Mat2 K n) * e23 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 1 := by
  rw [← e23_mul, Units.mul_inv, e23_one]

private lemma e23_inv_mul {K : Type*} [Field K] {n : ℕ} (u : (Mat2 K n)ˣ) :
    e23 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e23 (u : Mat2 K n) = 1 := by
  rw [← e23_mul, Units.inv_mul, e23_one]

private lemma lemma41_a {K : Type*} [Field K] {n : ℕ} (u v w : (Mat2 K n)ˣ) :
    ybc (u : Mat2 K n) w v * e23 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) +
      e12 (u : Mat2 K n) * ybc ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) v w = 0 := by
  dsimp only [ybc]
  rw [sub_mul, mul_sub]
  simp only [mul_assoc, e23_mul_inv, mul_one]
  rw [← mul_assoc (e12 (u : Mat2 K n)) (e12 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n)),
    e12_mul_inv, one_mul]
  abel

private lemma lemma41_b {K : Type*} [Field K] {n : ℕ} (u v w : (Mat2 K n)ˣ) :
    ybc (u : Mat2 K n) w v * e12 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) +
      e23 (v : Mat2 K n) * ybc (w : Mat2 K n) u ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0 := by
  dsimp only [ybc]
  rw [sub_mul, mul_sub]
  simp only [mul_assoc, e12_mul_inv, mul_one]
  rw [← mul_assoc (e23 (v : Mat2 K n)) (e23 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n)),
    e23_mul_inv, one_mul]
  abel

private lemma equiv_a {K : Type*} [Field K] {n : ℕ} (u v w : (Mat2 K n)ˣ) :
    ybc (u : Mat2 K n) w v = 0 ↔ ybc ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) v w = 0 := by
  have h := lemma41_a u v w
  constructor
  · intro h0
    rw [h0, zero_mul, zero_add] at h
    have h1 := congr_arg (e12 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * ·) h
    rw [← mul_assoc, e12_inv_mul, one_mul, mul_zero] at h1
    exact h1
  · intro h0
    rw [h0, mul_zero, add_zero] at h
    have h1 := congr_arg (· * e23 (u : Mat2 K n)) h
    rw [mul_assoc, e23_inv_mul, mul_one, zero_mul] at h1
    exact h1

private lemma equiv_b {K : Type*} [Field K] {n : ℕ} (u v w : (Mat2 K n)ˣ) :
    ybc (u : Mat2 K n) w v = 0 ↔ ybc (w : Mat2 K n) u ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0 := by
  have h := lemma41_b u v w
  constructor
  · intro h0
    rw [h0, zero_mul, zero_add] at h
    have h1 := congr_arg (e23 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * ·) h
    rw [← mul_assoc, e23_inv_mul, one_mul, mul_zero] at h1
    exact h1
  · intro h0
    rw [h0, mul_zero, add_zero] at h
    have h1 := congr_arg (· * e12 (v : Mat2 K n)) h
    rw [mul_assoc, e12_inv_mul, mul_one, zero_mul] at h1
    exact h1

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14883.main := by
  intro K _ n u v w
  refine ⟨⟨lemma41_a u v w, lemma41_b u v w⟩, equiv_b u v w, equiv_a u v w, ?_, ?_, ?_, ?_⟩
  · exact (equiv_b u v w).trans ((equiv_a w v⁻¹ u).trans (equiv_b w⁻¹ u v⁻¹))
  · exact (equiv_a u v w).trans (equiv_b u⁻¹ w v)
  · exact (equiv_b u v w).trans (equiv_a w v⁻¹ u)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [ybc]; rw [e12_one, e23_one, one_mul, mul_one, sub_self]
    · dsimp only [ybc]; rw [e12_one, e23_one, one_mul, mul_one, sub_self]
    · dsimp only [ybc]; rw [e23_one, e12_one, mul_one, mul_one, e12_mul_inv, e23_inv_mul, sub_self]
    · dsimp only [ybc]; rw [e23_one, e12_one, mul_one, mul_one, e12_inv_mul, e23_mul_inv, sub_self]
