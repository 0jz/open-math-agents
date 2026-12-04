import OMAStatements.S_arxiv_1805_03603

namespace OMA.S_arxiv_1805_03603

open scoped Matrix

private def blockMat {K : Type*} {m n : ℕ}
    (B : Fin m → Fin m → Matrix (Fin n) (Fin n) K) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) K :=
  Matrix.of fun p q => B p.1 q.1 p.2 q.2

private lemma blockMat_mul {K : Type*} [CommRing K] {m n : ℕ}
    (B₁ B₂ : Fin m → Fin m → Matrix (Fin n) (Fin n) K) :
    blockMat B₁ * blockMat B₂ = blockMat (fun i j => ∑ k : Fin m, B₁ i k * B₂ k j) := by
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [blockMat, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]

private lemma det_blockMat_upper {K : Type*} [CommRing K] {m n : ℕ}
    (B : Fin m → Fin m → Matrix (Fin n) (Fin n) K)
    (hB : ∀ i j : Fin m, j < i → B i j = 0) :
    (blockMat B).det = ∏ k : Fin m, (B k k).det := by
  have htri : (blockMat B).BlockTriangular Prod.fst := by
    intro p q hpq
    change B p.1 q.1 p.2 q.2 = 0
    rw [hB p.1 q.1 hpq]
    rfl
  rw [htri.det_fintype]
  refine Finset.prod_congr rfl fun k _ => ?_
  let e : {p : Fin m × Fin n // p.1 = k} ≃ Fin n :=
    { toFun := fun p => p.1.2
      invFun := fun r => ⟨(k, r), rfl⟩
      left_inv := fun ⟨⟨i, r⟩, hi⟩ => Subtype.ext (Prod.ext hi.symm rfl)
      right_inv := fun _ => rfl }
  rw [← Matrix.det_reindex_self e]
  rfl

private lemma det_blockMat_lower {K : Type*} [CommRing K] {m n : ℕ}
    (B : Fin m → Fin m → Matrix (Fin n) (Fin n) K)
    (hB : ∀ i j : Fin m, i < j → B i j = 0) :
    (blockMat B).det = ∏ k : Fin m, (B k k).det := by
  rw [← Matrix.det_transpose]
  have htr : (blockMat B)ᵀ = blockMat (fun i j => (B j i)ᵀ) := by
    ext ⟨i, r⟩ ⟨j, c⟩; rfl
  rw [htr, det_blockMat_upper]
  · refine Finset.prod_congr rfl fun k _ => Matrix.det_transpose (B k k)
  · intro i j hji
    rw [hB j i hji, Matrix.transpose_zero]

private def Tblock {K : Type*} [CommRing K] {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) K) (m : ℕ) (i j : Fin m) :
    Matrix (Fin n) (Fin n) K :=
  if i.val = j.val then A i.val
  else if i.val + 1 = j.val then 1
  else if i.val = j.val + 1 then -1
  else 0

private lemma Tblock_diag {K : Type*} [CommRing K] {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) K) (m : ℕ) (i j : Fin m) (h : i.val = j.val) :
    Tblock A m i j = A i.val := by
  unfold Tblock; rw [if_pos h]

private lemma Tblock_super {K : Type*} [CommRing K] {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) K) (m : ℕ) (i j : Fin m) (h : i.val + 1 = j.val) :
    Tblock A m i j = 1 := by
  unfold Tblock; rw [if_neg (by omega), if_pos h]

private lemma Tblock_sub {K : Type*} [CommRing K] {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) K) (m : ℕ) (i j : Fin m) (h : i.val = j.val + 1) :
    Tblock A m i j = -1 := by
  unfold Tblock; rw [if_neg (by omega), if_neg (by omega), if_pos h]

private lemma Tblock_zero {K : Type*} [CommRing K] {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) K) (m : ℕ) (i j : Fin m)
    (h1 : i.val ≠ j.val) (h2 : i.val + 1 ≠ j.val) (h3 : i.val ≠ j.val + 1) :
    Tblock A m i j = 0 := by
  unfold Tblock; rw [if_neg h1, if_neg h2, if_neg h3]

private def LPblock {K : Type*} [CommRing K] {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) K) (m' : ℕ) (i j : Fin (m' + 1)) :
    Matrix (Fin n) (Fin n) K :=
  if i.val = 0 then P A j.val
  else if i = j then 1
  else 0

private def LQblock {K : Type*} [CommRing K] {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) K) (m' : ℕ) (i j : Fin (m' + 1)) :
    Matrix (Fin n) (Fin n) K :=
  if i.val = m' then Q (fun t => A (t + (j.val + 1))) (m' - j.val)
  else if i = j then 1
  else 0

private lemma Q_shift_rec {R : Type*} [Ring R] (A : ℕ → R) (s d : ℕ) :
    Q (fun t => A (t + s)) (d + 2) =
      -Q (fun t => A (t + (s + 1))) (d + 1) * A s + Q (fun t => A (t + (s + 2))) d := by
  have h1 : (fun i => A ((i + 1) + s)) = (fun t => A (t + (s + 1))) := by
    ext i; congr 1; omega
  have h2 : (fun i => A ((i + 2) + s)) = (fun t => A (t + (s + 2))) := by
    ext i; congr 1; omega
  change -Q (fun i => A ((i + 1) + s)) (d + 1) * A (0 + s) + Q (fun i => A ((i + 2) + s)) d = _
  rw [h1, h2, Nat.zero_add]

private lemma LP_mul_T_row0 {K : Type*} [CommRing K] {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) K) (m' : ℕ) (j : Fin (m' + 1)) :
    ∑ k : Fin (m' + 1), LPblock A m' ⟨0, Nat.succ_pos m'⟩ k * Tblock A (m' + 1) k j =
      if j.val = m' then P A (m' + 1) else 0 := by
  have hLP : ∀ k : Fin (m' + 1), LPblock A m' ⟨0, Nat.succ_pos m'⟩ k = P A k.val := by
    intro k; simp [LPblock]
  simp_rw [hLP]
  by_cases hj0 : j.val = 0
  · by_cases hm0 : m' = 0
    · subst hm0
      rw [Finset.sum_eq_single ⟨0, Nat.succ_pos 0⟩]
      · rw [Tblock_diag _ _ _ _ (by simp [hj0])]
        simp [P]
      · intro k _ hk; exact absurd (Fin.ext (by omega)) hk
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h1lt : 1 < m' + 1 := by omega
      have hsum :
          ∑ k : Fin (m' + 1), P A k.val * Tblock A (m' + 1) k j =
            P A 0 * Tblock A (m' + 1) ⟨0, Nat.succ_pos m'⟩ j +
            P A 1 * Tblock A (m' + 1) ⟨1, h1lt⟩ j := by
        rw [← Finset.sum_subset (s₁ := {⟨0, Nat.succ_pos m'⟩, ⟨1, h1lt⟩}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hk
          rw [Tblock_zero _ _ _ _ (by omega) (by omega) (by omega), mul_zero]
      rw [hsum, Tblock_diag _ _ _ _ (by simp [hj0]), Tblock_sub _ _ _ _ (by simp [hj0]), P, P]
      rw [if_neg (by omega)]
      simp
  · by_cases hjm : j.val = m'
    · have hjm1 : j.val - 1 < m' + 1 := by omega
      have hsum :
          ∑ k : Fin (m' + 1), P A k.val * Tblock A (m' + 1) k j =
            P A (j.val - 1) * Tblock A (m' + 1) ⟨j.val - 1, hjm1⟩ j +
            P A j.val * Tblock A (m' + 1) j j := by
        rw [← Finset.sum_subset (s₁ := {⟨j.val - 1, hjm1⟩, j}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; omega)]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hk
          rw [Tblock_zero _ _ _ _ (by omega) (by omega) (by omega), mul_zero]
      rw [hsum, Tblock_super _ _ _ _ (by dsimp; omega), Tblock_diag _ _ _ _ rfl, mul_one, if_pos hjm]
      have hP : ∀ u : ℕ, 0 < u → P A (u - 1) + P A u * A u = P A (u + 1) := by
        intro u hu
        cases u with
        | zero => omega
        | succ s => simp only [Nat.add_sub_cancel, P, add_comm]
      rw [hjm]
      exact hP m' (by omega)
    · have hjm1 : j.val - 1 < m' + 1 := by omega
      have hjp1 : j.val + 1 < m' + 1 := by omega
      have hsum :
          ∑ k : Fin (m' + 1), P A k.val * Tblock A (m' + 1) k j =
            P A (j.val - 1) * Tblock A (m' + 1) ⟨j.val - 1, hjm1⟩ j +
            P A j.val * Tblock A (m' + 1) j j +
            P A (j.val + 1) * Tblock A (m' + 1) ⟨j.val + 1, hjp1⟩ j := by
        rw [← Finset.sum_subset (s₁ := {⟨j.val - 1, hjm1⟩, j, ⟨j.val + 1, hjp1⟩})
          (Finset.subset_univ _)]
        · have hne1 : j ≠ ⟨j.val + 1, hjp1⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hnot : (⟨j.val - 1, hjm1⟩ : Fin (m' + 1)) ∉ ({j, ⟨j.val + 1, hjp1⟩} : Finset _) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff]
            omega
          rw [Finset.sum_insert hnot, Finset.sum_pair hne1]
          abel
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hk
          rw [Tblock_zero _ _ _ _ (by omega) (by omega) (by omega), mul_zero]
      rw [hsum, Tblock_super _ _ _ _ (by dsimp; omega), Tblock_diag _ _ _ _ rfl,
        Tblock_sub _ _ _ _ rfl, mul_one, mul_neg, mul_one, if_neg hjm]
      have hP : ∀ u : ℕ, 0 < u → P A (u - 1) + P A u * A u + -P A (u + 1) = 0 := by
        intro u hu
        cases u with
        | zero => omega
        | succ s =>
          simp only [Nat.add_sub_cancel, P]
          rw [add_comm (P A s), add_neg_cancel]
      exact hP j.val (by omega)

private lemma LQ_mul_T_rowLast {K : Type*} [CommRing K] {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) K) (m' : ℕ) (j : Fin (m' + 1)) :
    ∑ k : Fin (m' + 1), LQblock A m' ⟨m', Nat.lt_succ_self m'⟩ k * Tblock A (m' + 1) k j =
      if j.val = 0 then -Q A (m' + 1) else 0 := by
  have hLQ : ∀ k : Fin (m' + 1),
      LQblock A m' ⟨m', Nat.lt_succ_self m'⟩ k = Q (fun t => A (t + (k.val + 1))) (m' - k.val) := by
    intro k; simp [LQblock]
  simp_rw [hLQ]
  by_cases hj0 : j.val = 0
  · by_cases hm0 : m' = 0
    · subst hm0
      rw [Finset.sum_eq_single ⟨0, Nat.succ_pos 0⟩]
      · rw [Tblock_diag _ _ _ _ (by simp [hj0])]
        simp [Q]
      · intro k _ hk; exact absurd (Fin.ext (by omega)) hk
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h1lt : 1 < m' + 1 := by omega
      have hsum :
          ∑ k : Fin (m' + 1), Q (fun t => A (t + (k.val + 1))) (m' - k.val) * Tblock A (m' + 1) k j =
            Q (fun t => A (t + 1)) m' * Tblock A (m' + 1) ⟨0, Nat.succ_pos m'⟩ j +
            Q (fun t => A (t + 2)) (m' - 1) * Tblock A (m' + 1) ⟨1, h1lt⟩ j := by
        rw [← Finset.sum_subset (s₁ := {⟨0, Nat.succ_pos m'⟩, ⟨1, h1lt⟩}) (Finset.subset_univ _)]
        · have hne01 : (⟨0, Nat.succ_pos m'⟩ : Fin (m' + 1)) ≠ ⟨1, h1lt⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [Finset.sum_pair hne01]
          simp only [Nat.zero_add, Nat.sub_zero]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hk
          rw [Tblock_zero _ _ _ _ (by omega) (by omega) (by omega), mul_zero]
      rw [hsum, if_pos hj0, Tblock_diag _ _ _ _ (by simp [hj0]),
        Tblock_sub _ _ _ _ (by simp [hj0]), mul_neg, mul_one]
      have hQ0 : ∀ u : ℕ, 0 < u →
          Q (fun t => A (t + 1)) u * A 0 + -Q (fun t => A (t + 2)) (u - 1) = -Q A (u + 1) := by
        intro u hu
        cases u with
        | zero => omega
        | succ d =>
          simp only [Nat.add_sub_cancel]
          have hQrec := Q_shift_rec A 0 d
          simp only [Nat.add_zero, Nat.zero_add] at hQrec
          rw [hQrec, neg_add, neg_mul, neg_neg]
      exact hQ0 m' (by omega)
  · by_cases hjm : j.val = m'
    · have hjm1 : j.val - 1 < m' + 1 := by omega
      have hsum :
          ∑ k : Fin (m' + 1), Q (fun t => A (t + (k.val + 1))) (m' - k.val) * Tblock A (m' + 1) k j =
            Q (fun t => A (t + (j.val - 1 + 1))) (m' - (j.val - 1)) *
              Tblock A (m' + 1) ⟨j.val - 1, hjm1⟩ j +
            Q (fun t => A (t + (j.val + 1))) (m' - j.val) * Tblock A (m' + 1) j j := by
        rw [← Finset.sum_subset (s₁ := {⟨j.val - 1, hjm1⟩, j}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; omega)]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hk
          rw [Tblock_zero _ _ _ _ (by omega) (by omega) (by omega), mul_zero]
      rw [hsum, if_neg hj0, Tblock_super _ _ _ _ (by dsimp; omega), Tblock_diag _ _ _ _ rfl,
        mul_one, show j.val - 1 + 1 = j.val by omega,
        show m' - (j.val - 1) = 1 by omega, show m' - j.val = 0 by omega, Q, Q, Nat.zero_add]
      simp
    · have hjm1 : j.val - 1 < m' + 1 := by omega
      have hjp1 : j.val + 1 < m' + 1 := by omega
      have hsum :
          ∑ k : Fin (m' + 1), Q (fun t => A (t + (k.val + 1))) (m' - k.val) * Tblock A (m' + 1) k j =
            Q (fun t => A (t + (j.val - 1 + 1))) (m' - (j.val - 1)) *
              Tblock A (m' + 1) ⟨j.val - 1, hjm1⟩ j +
            Q (fun t => A (t + (j.val + 1))) (m' - j.val) * Tblock A (m' + 1) j j +
            Q (fun t => A (t + (j.val + 1 + 1))) (m' - (j.val + 1)) *
              Tblock A (m' + 1) ⟨j.val + 1, hjp1⟩ j := by
        rw [← Finset.sum_subset (s₁ := {⟨j.val - 1, hjm1⟩, j, ⟨j.val + 1, hjp1⟩})
          (Finset.subset_univ _)]
        · have hne1 : j ≠ ⟨j.val + 1, hjp1⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hnot : (⟨j.val - 1, hjm1⟩ : Fin (m' + 1)) ∉ ({j, ⟨j.val + 1, hjp1⟩} : Finset _) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff]
            omega
          rw [Finset.sum_insert hnot, Finset.sum_pair hne1]
          abel
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hk
          rw [Tblock_zero _ _ _ _ (by omega) (by omega) (by omega), mul_zero]
      rw [hsum, if_neg hj0, Tblock_super _ _ _ _ (by dsimp; omega), Tblock_diag _ _ _ _ rfl,
        Tblock_sub _ _ _ _ rfl, mul_one, mul_neg, mul_one,
        show j.val - 1 + 1 = j.val by omega, show j.val + 1 + 1 = j.val + 2 by omega]
      obtain ⟨d, hd⟩ : ∃ d, m' - (j.val + 1) = d := ⟨m' - (j.val + 1), rfl⟩
      have hd1 : m' - j.val = d + 1 := by omega
      have hd2 : m' - (j.val - 1) = d + 2 := by omega
      rw [hd, hd1, hd2, Q_shift_rec A j.val d, neg_mul]
      set X := Q (fun t => A (t + (j.val + 1))) (d + 1) * A j.val
      set Y := Q (fun t => A (t + (j.val + 2))) d
      abel

private def cycShift (m' : ℕ) : Equiv.Perm (Fin (m' + 1)) where
  toFun i := if h : i.val < m' then ⟨i.val + 1, by omega⟩ else ⟨0, Nat.succ_pos m'⟩
  invFun i := if h : i.val = 0 then ⟨m', Nat.lt_succ_self m'⟩ else ⟨i.val - 1, by omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val < m'
    · simp [h]
    · have : i.val = m' := by omega
      simp [h, this]
  right_inv i := by
    apply Fin.ext
    by_cases h : i.val = 0
    · simp [h]
    · have hlt : i.val - 1 < m' := by omega
      simp [h, hlt]
      omega

private lemma w_main : ∀ (K : Type) [Field K] (n m : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) K),
    (P A m).det = (-1) ^ (m * n) * (Q A m).det := by
  intro K _ n m A
  cases m with
  | zero => simp [P, Q]
  | succ m' =>
    let T := blockMat (Tblock A (m' + 1))
    let LP := blockMat (LPblock A m')
    let LQ := blockMat (LQblock A m')
    have hdetLP : LP.det = 1 := by
      rw [det_blockMat_upper]
      · refine Finset.prod_eq_one fun k _ => ?_
        by_cases hk0 : k.val = 0
        · simp [LPblock, hk0, P]
        · simp [LPblock, hk0]
      · intro i j hji
        have hi0 : i.val ≠ 0 := by
          have : j.val < i.val := hji; omega
        have hij : i ≠ j := ne_of_gt hji
        simp [LPblock, hi0, hij]
    have hdetLQ : LQ.det = 1 := by
      rw [det_blockMat_lower]
      · refine Finset.prod_eq_one fun k _ => ?_
        by_cases hkm : k.val = m'
        · simp [LQblock, hkm, Q]
        · simp [LQblock, hkm]
      · intro i j hij
        have him : i.val ≠ m' := by
          have : i.val < j.val := hij; omega
        have hne : i ≠ j := ne_of_lt hij
        simp [LQblock, him, hne]
    let σ : Equiv.Perm (Fin (m' + 1)) := cycShift m'
    let τ : Equiv.Perm (Fin (m' + 1) × Fin n) := Equiv.prodCongr σ (Equiv.refl (Fin n))
    let U := (LP * T).submatrix τ id
    let V := (LQ * T).submatrix τ.symm id
    have hdetUV : U.det = V.det := by
      have hU : U.det = Equiv.Perm.sign τ * T.det := by
        dsimp only [U]
        rw [Matrix.det_permute, Matrix.det_mul, hdetLP, one_mul]
      have hV : V.det = Equiv.Perm.sign τ.symm * T.det := by
        dsimp only [V]
        rw [Matrix.det_permute, Matrix.det_mul, hdetLQ, one_mul]
      have hsign : (Equiv.Perm.sign τ.symm : K) = Equiv.Perm.sign τ := by
        change (Equiv.Perm.sign (τ⁻¹) : K) = Equiv.Perm.sign τ
        rw [map_inv, Int.units_inv_eq_self]
      rw [hU, hV, hsign]
    have hσ_val : ∀ i : Fin (m' + 1),
        (σ i).val = if i.val < m' then i.val + 1 else 0 := by
      intro i
      dsimp only [σ, cycShift, Equiv.coe_fn_mk]
      split_ifs <;> rfl
    have hσinv_val : ∀ i : Fin (m' + 1),
        (σ.symm i).val = if i.val = 0 then m' else i.val - 1 := by
      intro i
      dsimp only [σ, cycShift, Equiv.coe_fn_symm_mk]
      split_ifs <;> rfl
    have hU_eq : U = blockMat (fun i j => ∑ k : Fin (m' + 1), LPblock A m' (σ i) k * Tblock A (m' + 1) k j) := by
      dsimp only [U, LP, T]
      rw [blockMat_mul]
      ext ⟨i, r⟩ ⟨j, c⟩
      rfl
    have hdetU : U.det = (-1 : K) ^ (m' * n) * (P A (m' + 1)).det := by
      rw [hU_eq, det_blockMat_upper]
      · have hdiag : ∀ k : Fin (m' + 1),
            (∑ l : Fin (m' + 1), LPblock A m' (σ k) l * Tblock A (m' + 1) l k).det =
              if k.val = m' then (P A (m' + 1)).det else (-1 : K) ^ n := by
          intro k
          by_cases hkm : k.val = m'
          · have hσk : σ k = ⟨0, Nat.succ_pos m'⟩ := Fin.ext (by rw [hσ_val]; simp [hkm])
            rw [hσk, LP_mul_T_row0, if_pos hkm, if_pos hkm]
          · have hklt : k.val < m' := by omega
            have hσk0 : (σ k).val ≠ 0 := by rw [hσ_val, if_pos hklt]; omega
            have hrow : ∑ l : Fin (m' + 1), LPblock A m' (σ k) l * Tblock A (m' + 1) l k =
                Tblock A (m' + 1) (σ k) k := by
              rw [Finset.sum_eq_single (σ k)]
              · simp [LPblock, hσk0]
              · intro l _ hl
                have hne : σ k ≠ l := hl.symm
                simp [LPblock, hσk0, hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hTneg : Tblock A (m' + 1) (σ k) k = -1 :=
              Tblock_sub A (m' + 1) (σ k) k (by rw [hσ_val, if_pos hklt])
            rw [hrow, hTneg, if_neg hkm, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin]
        simp_rw [hdiag]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        have hcard1 : (Finset.univ.filter (fun k : Fin (m' + 1) => k.val = m')).card = 1 := by
          have : Finset.univ.filter (fun k : Fin (m' + 1) => k.val = m') = {Fin.last m'} := by
            ext k; simp [Fin.ext_iff]
          rw [this, Finset.card_singleton]
        have hcard2 : (Finset.univ.filter (fun k : Fin (m' + 1) => ¬ k.val = m')).card = m' := by
          have : Finset.univ.filter (fun k : Fin (m' + 1) => ¬ k.val = m') =
              Finset.univ.erase (Fin.last m') := by
            ext k; simp [Fin.ext_iff]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
          omega
        rw [hcard1, hcard2, pow_one, ← pow_mul, mul_comm n m', mul_comm]
      · intro i j hji
        by_cases him : i.val = m'
        · have hσi : σ i = ⟨0, Nat.succ_pos m'⟩ := Fin.ext (by rw [hσ_val]; simp [him])
          have hjm : j.val ≠ m' := by
            have : j.val < i.val := hji; omega
          rw [hσi, LP_mul_T_row0, if_neg hjm]
        · have hilt : i.val < m' := by omega
          have hσi0 : (σ i).val ≠ 0 := by rw [hσ_val, if_pos hilt]; omega
          have hrow : ∑ l : Fin (m' + 1), LPblock A m' (σ i) l * Tblock A (m' + 1) l j =
              Tblock A (m' + 1) (σ i) j := by
            rw [Finset.sum_eq_single (σ i)]
            · simp [LPblock, hσi0]
            · intro l _ hl
              have hne : σ i ≠ l := hl.symm
              simp [LPblock, hσi0, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hrow]
          have hv : (σ i).val = i.val + 1 := by rw [hσ_val, if_pos hilt]
          have hjlt : j.val < i.val := hji
          exact Tblock_zero A (m' + 1) (σ i) j (by omega) (by omega) (by omega)
    have hV_eq : V = blockMat (fun i j => ∑ k : Fin (m' + 1), LQblock A m' (σ.symm i) k * Tblock A (m' + 1) k j) := by
      dsimp only [V, LQ, T]
      rw [blockMat_mul]
      ext ⟨i, r⟩ ⟨j, c⟩
      rfl
    have hdetV : V.det = (-1 : K) ^ n * (Q A (m' + 1)).det := by
      rw [hV_eq, det_blockMat_lower]
      · rw [Finset.prod_eq_single ⟨0, Nat.succ_pos m'⟩]
        · have hσ0 : σ.symm ⟨0, Nat.succ_pos m'⟩ = ⟨m', Nat.lt_succ_self m'⟩ :=
            Fin.ext (by rw [hσinv_val]; simp)
          rw [hσ0, LQ_mul_T_rowLast, if_pos rfl, Matrix.det_neg, Fintype.card_fin]
        · intro k _ hk0
          have hkv : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
          have hσkm : (σ.symm k).val ≠ m' := by rw [hσinv_val, if_neg hkv]; omega
          have hrow : ∑ l : Fin (m' + 1), LQblock A m' (σ.symm k) l * Tblock A (m' + 1) l k =
              Tblock A (m' + 1) (σ.symm k) k := by
            rw [Finset.sum_eq_single (σ.symm k)]
            · simp [LQblock, hσkm]
            · intro l _ hl
              have hne : σ.symm k ≠ l := hl.symm
              simp [LQblock, hσkm, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hT1 : Tblock A (m' + 1) (σ.symm k) k = 1 :=
            Tblock_super A (m' + 1) (σ.symm k) k (by rw [hσinv_val, if_neg hkv]; omega)
          rw [hrow, hT1, Matrix.det_one]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i j hij
        by_cases hi0 : i.val = 0
        · have hσ0 : σ.symm i = ⟨m', Nat.lt_succ_self m'⟩ :=
            Fin.ext (by rw [hσinv_val, if_pos hi0])
          have hj0 : j.val ≠ 0 := by
            have : i.val < j.val := hij; omega
          rw [hσ0, LQ_mul_T_rowLast, if_neg hj0]
        · have hσim : (σ.symm i).val ≠ m' := by rw [hσinv_val, if_neg hi0]; omega
          have hrow : ∑ l : Fin (m' + 1), LQblock A m' (σ.symm i) l * Tblock A (m' + 1) l j =
              Tblock A (m' + 1) (σ.symm i) j := by
            rw [Finset.sum_eq_single (σ.symm i)]
            · simp [LQblock, hσim]
            · intro l _ hl
              have hne : σ.symm i ≠ l := hl.symm
              simp [LQblock, hσim, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hrow]
          have hv : (σ.symm i).val = i.val - 1 := by rw [hσinv_val, if_neg hi0]
          have hilt : i.val < j.val := hij
          exact Tblock_zero A (m' + 1) (σ.symm i) j (by omega) (by omega) (by omega)
    have hmul : (-1 : K) ^ (m' * n) * (P A (m' + 1)).det = (-1 : K) ^ n * (Q A (m' + 1)).det := by
      rw [← hdetU, ← hdetV, hdetUV]
    calc
      (P A (m' + 1)).det
          = (-1 : K) ^ (m' * n) * ((-1 : K) ^ (m' * n) * (P A (m' + 1)).det) := by
            rw [← mul_assoc, ← pow_add, show m' * n + m' * n = 2 * (m' * n) by omega,
              pow_mul, neg_one_sq, one_pow, one_mul]
      _ = (-1 : K) ^ (m' * n) * ((-1 : K) ^ n * (Q A (m' + 1)).det) := by rw [hmul]
      _ = (-1 : K) ^ ((m' + 1) * n) * (Q A (m' + 1)).det := by
            rw [← mul_assoc, ← pow_add, Nat.add_mul, one_mul]

end OMA.S_arxiv_1805_03603

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_03603.main := OMA.S_arxiv_1805_03603.w_main
