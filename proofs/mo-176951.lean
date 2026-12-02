import OMAStatements.S_mo_176951

open Finset
open OMA.S_mo_176951

namespace OMA.DetBound

noncomputable abbrev box (B : ℕ) : Finset ℤ := Icc (-(B : ℤ)) (B : ℤ)

abbrev q (B : ℕ) : ℚ := 2 * (B : ℚ) + 1
abbrev v (B : ℕ) : ℚ := (B : ℚ) * ((B : ℚ) + 1) / 3

lemma box_card (B : ℕ) : (box B).card = 2 * B + 1 := by
  rw [box, Int.card_Icc]
  omega

lemma box_linear (B : ℕ) : ∑ x ∈ box B, (x : ℚ) = 0 := by
  have h : (∑ x ∈ box B, (x : ℚ)) = ∑ x ∈ box B, - (x : ℚ) := by
    apply Finset.sum_bij (fun x _ => -x)
    · intro x hx
      simp only [box, mem_Icc] at hx ⊢
      omega
    · intro a ha b hb hab
      omega
    · intro b hb
      refine ⟨-b, ?_, by simp⟩
      simp only [box, mem_Icc] at hb ⊢
      omega
    · intro a ha
      simp
  rw [Finset.sum_neg_distrib] at h
  linarith

lemma box_square (B : ℕ) : ∑ x ∈ box B, (x : ℚ) ^ 2 = q B * v B := by
  induction B with
  | zero => norm_num [box, q, v]
  | succ B ih =>
    have he : box (B + 1) = insert (-(B : ℤ) - 1) (insert ((B : ℤ) + 1) (box B)) := by
      ext x
      simp only [box, mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hp : (B : ℤ) + 1 ∉ box B := by simp [box]
    have hn : -(B : ℤ) - 1 ∉ insert ((B : ℤ) + 1) (box B) := by
      simp only [box, mem_Icc, mem_insert]
      omega
    rw [he, sum_insert hn, sum_insert hp, ih]
    dsimp [q, v]
    push_cast
    ring

lemma matrices_card (k B : ℕ) : ((boundedMatrices k B).card : ℚ) = q B ^ (k ^ 2) := by
  simp only [boundedMatrices, card_map, Fintype.card_piFinset_const, box_card, ← pow_mul,
    pow_two k, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, q]

lemma matrix_prod (k B : ℕ) (f : Fin k → (Fin k → ℤ) → ℚ) :
    ∑ A ∈ boundedMatrices k B, ∏ i, f i (A i) =
      ∏ i, ∑ r ∈ Fintype.piFinset (fun _ : Fin k => box B), f i r := by
  rw [boundedMatrices, sum_map]
  exact Finset.sum_prod_piFinset _ f

lemma row_prod (k B : ℕ) (a b : Fin k) :
    ∑ r ∈ Fintype.piFinset (fun _ : Fin k => box B), (r a : ℚ) * (r b : ℚ) =
      if a = b then q B ^ k * v B else 0 := by
  classical
  let g (j : Fin k) (x : ℤ) : ℚ := (if j = a then (x : ℚ) else 1) * (if j = b then (x : ℚ) else 1)
  have h (r : Fin k → ℤ) : (∏ j, g j (r j)) = (r a : ℚ) * (r b : ℚ) := by
    simp only [g, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  simp_rw [← h]
  rw [Finset.sum_prod_piFinset]
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl]
    have hcell (j : Fin k) : (∑ x ∈ box B, g j x) = q B * (if j = a then v B else 1) := by
      by_cases hja : j = a
      · simpa [g, hja, pow_two] using box_square B
      · simp only [g, hja, if_false, mul_one, sum_const, nsmul_eq_mul, box_card, q]
        push_cast
        ring
    simp_rw [hcell]
    rw [Finset.prod_mul_distrib]
    simp
  · rw [if_neg hab]
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simpa [g, hab] using box_linear B

lemma det_expand (k : ℕ) (A : Matrix (Fin k) (Fin k) ℤ) :
    (A.det : ℚ) = ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i, (A i (σ i) : ℚ) := by
  rw [← Matrix.det_transpose A, Matrix.det_apply']
  push_cast
  rfl

lemma moment (k B : ℕ) : ∑ A ∈ boundedMatrices k B, (A.det : ℚ) ^ 2 =
    q B ^ (k ^ 2) * ((Nat.factorial k : ℚ) * v B ^ k) := by
  classical
  let coef (σ : Equiv.Perm (Fin k)) : ℚ := ((Equiv.Perm.sign σ : ℤ) : ℚ)
  let f (σ : Equiv.Perm (Fin k)) (A : Matrix (Fin k) (Fin k) ℤ) : ℚ :=
    coef σ * ∏ i, (A i (σ i) : ℚ)
  have hdet (A : Matrix (Fin k) (Fin k) ℤ) : (A.det : ℚ) = ∑ σ, f σ A := det_expand k A
  have cross (σ τ : Equiv.Perm (Fin k)) :
      ∑ A ∈ boundedMatrices k B, f σ A * f τ A =
        if σ = τ then (q B ^ k * v B) ^ k else 0 := by
    have ht (A : Matrix (Fin k) (Fin k) ℤ) :
        f σ A * f τ A = (coef σ * coef τ) * ∏ i, ((A i (σ i) : ℚ) * (A i (τ i) : ℚ)) := by
      rw [Finset.prod_mul_distrib]
      dsimp [f]
      ring
    simp_rw [ht]
    rw [← Finset.mul_sum, matrix_prod k B (fun i r => (r (σ i) : ℚ) * (r (τ i) : ℚ))]
    simp_rw [row_prod]
    by_cases h : σ = τ
    · subst τ
      have hs : coef σ * coef σ = 1 := by
        dsimp [coef]
        exact_mod_cast Int.units_coe_mul_self (Equiv.Perm.sign σ)
      simp [hs]
    · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
        by_contra! hc
        exact h (Equiv.ext hc)
      rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
  calc
    _ = ∑ A ∈ boundedMatrices k B, ∑ σ, ∑ τ, f σ A * f τ A := by
      simp_rw [hdet, pow_two, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ σ, ∑ τ, ∑ A ∈ boundedMatrices k B, f σ A * f τ A := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun σ _ => Finset.sum_comm)
    _ = _ := by
      simp_rw [cross, Fintype.sum_ite_eq]
      simp [Fintype.card_perm, mul_pow, ← pow_mul, pow_two k, mul_left_comm]

lemma mem_boxMatrix {k B : ℕ} {A : Matrix (Fin k) (Fin k) ℤ} :
    A ∈ boundedMatrices k B ↔ ∀ i j, A i j ∈ box B := by
  rw [boundedMatrices, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩ i j
    exact Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp ha i) j
  · intro h
    refine ⟨fun i j => A i j, ?_, rfl⟩
    exact Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mpr (h i))

def flipRow {k : ℕ} (z : Fin k) (A : Matrix (Fin k) (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => if i = z then - A i j else A i j

lemma flip_flip {k : ℕ} (z : Fin k) (A : Matrix (Fin k) (Fin k) ℤ) : flipRow z (flipRow z A) = A := by
  ext i j
  by_cases h : i = z <;> simp [flipRow, h]

lemma flip_mem {k B : ℕ} (z : Fin k) {A : Matrix (Fin k) (Fin k) ℤ}
    (h : A ∈ boundedMatrices k B) : flipRow z A ∈ boundedMatrices k B := by
  rw [mem_boxMatrix] at h ⊢
  intro i j
  specialize h i j
  by_cases e : i = z
  · simp only [flipRow, Matrix.of_apply, e, if_true, box, mem_Icc] at h ⊢
    omega
  · simpa [flipRow, e] using h

lemma flip_det {k : ℕ} (z : Fin k) (A : Matrix (Fin k) (Fin k) ℤ) : (flipRow z A).det = -A.det := by
  have e : flipRow z A = A.updateRow z ((-1 : ℤ) • A z) := by
    ext i j
    by_cases h : i = z <;> simp [flipRow, Matrix.updateRow, Function.update, h]
  rw [e, Matrix.det_updateRow_smul]
  simp

end OMA.DetBound

open OMA.DetBound

theorem OMA.solution : type_of% @OMA.S_mo_176951.main := by
  intro k B C hk _ _ _
  classical
  let z : Fin k := ⟨0, hk⟩
  let S := boundedMatrices k B
  let P := S.filter (fun A => (C : ℤ) < A.det)
  let N := S.filter (fun A => A.det < -(C : ℤ))
  have hdis : Disjoint P N := by
    apply Finset.disjoint_left.mpr
    intro A hp hn
    have hp' := (Finset.mem_filter.mp hp).2
    have hn' := (Finset.mem_filter.mp hn).2
    omega
  have hcard : P.card = N.card := by
    apply Finset.card_bij' (fun A _ => flipRow z A) (fun A _ => flipRow z A)
    · intro A hA
      have ⟨hS, hd⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨flip_mem z hS, by rw [flip_det]; omega⟩
    · intro A hA
      have ⟨hS, hd⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨flip_mem z hS, by rw [flip_det]; omega⟩
    · intro A _
      exact flip_flip z A
    · intro A _
      exact flip_flip z A
  have hsub : P ∪ N ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hU : ((P ∪ N).card : ℚ) = 2 * (P.card : ℚ) := by
    rw [Finset.card_union_of_disjoint hdis, ← hcard, Nat.cast_add, two_mul]
  have hsize : 2 * (P.card : ℚ) ≤ q B ^ (k ^ 2) := by
    rw [← hU, ← matrices_card]
    exact_mod_cast Finset.card_le_card hsub
  let t : ℚ := (C : ℚ) + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have hsum : 2 * (P.card : ℚ) * t ^ 2 ≤ q B ^ (k ^ 2) * ((k.factorial : ℚ) * v B ^ k) := by
    rw [← hU, ← moment]
    calc
      _ = ∑ _A ∈ P ∪ N, t ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ P ∪ N, (A.det : ℚ) ^ 2 := by
        apply Finset.sum_le_sum
        intro A hA
        rcases Finset.mem_union.mp hA with hA | hA
        · have hI : (C : ℤ) + 1 ≤ A.det := by
            have hd := (Finset.mem_filter.mp hA).2
            omega
          have hQ : t ≤ (A.det : ℚ) := by dsimp [t]; exact_mod_cast hI
          nlinarith [sq_nonneg ((A.det : ℚ) - t)]
        · have hI : (C : ℤ) + 1 ≤ -A.det := by
            have hd := (Finset.mem_filter.mp hA).2
            omega
          have hQ : t ≤ -(A.det : ℚ) := by dsimp [t]; exact_mod_cast hI
          nlinarith [sq_nonneg ((A.det : ℚ) + t)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun A _ _ => sq_nonneg _)
  let M := q B ^ (k ^ 2)
  let E := (k.factorial : ℚ) * v B ^ k
  change (P.card : ℚ) ≤ M / 2 * min 1 (E / t ^ 2)
  rcases le_total (1 : ℚ) (E / t ^ 2) with h | h
  · rw [min_eq_left h, mul_one]
    change 2 * (P.card : ℚ) ≤ M at hsize
    linarith only [hsize]
  · rw [min_eq_right h, show M / 2 * (E / t ^ 2) = (M * E / 2) / t ^ 2 by ring]
    apply (le_div_iff₀ (sq_pos_of_pos ht)).2
    change 2 * (P.card : ℚ) * t ^ 2 ≤ M * E at hsum
    linarith only [hsum]
