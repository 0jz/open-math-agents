import OMAStatements.S_mo_184406
import Mathlib

namespace W268B
open Matrix OMA.S_mo_184406

lemma spectral {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) (hH : Hᵀ = H) :
    ∃ T : Matrix n n ℝ, Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧ (Tᵀ * H * T).IsDiag := by
  have hA : H.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hH]
  have h1 := hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h1
  have hs : (star (hA.eigenvectorUnitary : Matrix n n ℝ)) =
      (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨hA.eigenvectorUnitary, ?_, ?_, ?_⟩
  · rw [← hs]; exact Unitary.coe_star_mul_self _
  · rw [← hs]; exact Unitary.coe_mul_star_self _
  · rw [← hs, h1]; exact isDiag_diagonal _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mapc_mul (A B : Sq ι ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

lemma conj_re (T : Sq ι ℝ) (Q : Sq ι ℂ) :
    (conjugate T Q).map Complex.re = Tᵀ * Q.map Complex.re * T := by
  ext i j
  simp [conjugate, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]

lemma conj_im (T : Sq ι ℝ) (Q : Sq ι ℂ) :
    (conjugate T Q).map Complex.im = Tᵀ * Q.map Complex.im * T := by
  ext i j
  simp [conjugate, Matrix.mul_apply, Finset.sum_mul, Complex.im_sum]

lemma conj_orth (T : Sq ι ℝ) (Q : Sq ι ℂ) (h1 : Tᵀ * T = 1) (h2 : T * Tᵀ = 1)
    (hQ : Qᵀ * Q = 1) : (conjugate T Q)ᵀ * conjugate T Q = 1 := by
  have e1 : T.map Complex.ofReal * (T.map Complex.ofReal)ᵀ = 1 := by
    rw [← transpose_map, ← mapc_mul, h2]; simp
  have e2 : (T.map Complex.ofReal)ᵀ * T.map Complex.ofReal = 1 := by
    rw [← transpose_map, ← mapc_mul, h1]; simp
  simp only [conjugate, transpose_mul, transpose_map, transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (T.map Complex.ofReal), e1, Matrix.one_mul,
    ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul, e2]

lemma conj_comp (T D : Sq ι ℝ) (Q : Sq ι ℂ) :
    conjugate (T * D) Q = conjugate D (conjugate T Q) := by
  simp only [conjugate, transpose_mul, mapc_mul, Matrix.mul_assoc]

lemma gram_conj (T A : Sq ι ℝ) (h2 : T * Tᵀ = 1) :
    columnGram (Tᵀ * A * T) = Tᵀ * columnGram A * T := by
  simp only [columnGram, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T Tᵀ, h2, Matrix.one_mul]

lemma orth_mul (T D : Sq ι ℝ) (h1 : Tᵀ * T = 1) (h2 : T * Tᵀ = 1) (d1 : Dᵀ * D = 1)
    (d2 : D * Dᵀ = 1) : (T * D)ᵀ * (T * D) = 1 ∧ (T * D) * (T * D)ᵀ = 1 := by
  constructor
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᵀ, h1, Matrix.one_mul, d1]
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D, d2, Matrix.one_mul, h2]

lemma gram_split (Q : Sq ι ℂ) (hQ : Qᵀ * Q = 1) :
    columnGram (Q.map Complex.re) = 1 + columnGram (Q.map Complex.im) := by
  have h : (Qᵀ * Q).map Complex.re = (1 : Sq ι ℂ).map Complex.re := by rw [hQ]
  have h1 : (1 : Sq ι ℂ).map Complex.re = 1 := by simp
  have key : columnGram (Q.map Complex.re) - columnGram (Q.map Complex.im) =
      (Qᵀ * Q).map Complex.re := by
    ext i j
    simp [columnGram, Matrix.mul_apply, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
  rw [← sub_eq_iff_eq_add, key, h, h1]

lemma gram_symm (A : Sq ι ℝ) : (columnGram A)ᵀ = columnGram A := by
  simp [columnGram, transpose_mul]

lemma stepA (Q : Sq ι ℂ) (hQ : Qᵀ * Q = 1) :
    ∃ T : Sq ι ℝ, Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧ normal (conjugate T Q) := by
  obtain ⟨T, h1, h2, hd⟩ := spectral _ (gram_symm (Q.map Complex.im))
  refine ⟨T, h1, h2, ?_, ?_⟩
  · rw [conj_re, gram_conj _ _ h2, gram_split Q hQ, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, h1]
    exact isDiag_one.add hd
  · rw [conj_im, gram_conj _ _ h2]
    exact hd

lemma neg_rightHalf (z : ℂ) (h : ¬ rightHalf z) : rightHalf (-z) := by
  unfold rightHalf at *
  push Not at h
  rcases lt_or_eq_of_le h.1 with h1 | h1
  · left; simp; linarith
  · right; simp; constructor
    · linarith
    · linarith [h.2 h1]

lemma conj_diag_apply (d : ι → ℝ) (S : Sq ι ℂ) (i j : ι) :
    conjugate (diagonal d) S i j = (d i : ℂ) * S i j * (d j : ℂ) := by
  simp [conjugate, diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma diag_conj_apply (d : ι → ℝ) (M : Sq ι ℝ) (i j : ι) :
    ((diagonal d)ᵀ * M * diagonal d) i j = d i * M i j * d j := by
  simp [diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma stepB (a : Option ι) (S : Sq ι ℂ) :
    ∃ d : ι → ℝ, (∀ i, d i * d i = 1) ∧ rowOriented a (conjugate (diagonal d) S) := by
  classical
  let d : ι → ℝ := fun j => if ∃ i ∈ a, i ≠ j ∧ ¬ rightHalf (S i j) then -1 else 1
  refine ⟨d, fun i => ?_, ?_⟩
  · simp only [d]; split_ifs <;> norm_num
  · intro i hi j hij
    rw [conj_diag_apply]
    have hdi : d i = 1 := by
      simp only [d]
      rw [if_neg]
      rintro ⟨i', hi', hne, -⟩
      rw [Option.mem_def] at hi hi'
      rw [hi] at hi'
      exact hne (Option.some_injective _ hi').symm
    rw [hdi]
    by_cases hr : rightHalf (S i j)
    · have : d j = 1 := by
        simp only [d]
        rw [if_neg]
        rintro ⟨i', hi', -, hn⟩
        rw [Option.mem_def] at hi hi'
        rw [hi] at hi'
        cases Option.some_injective _ hi'
        exact hn hr
      rw [this]; simpa using hr
    · have : d j = -1 := by
        simp only [d]
        rw [if_pos ⟨i, hi, hij, hr⟩]
      rw [this]
      have := neg_rightHalf _ hr
      simpa using this

lemma diag_orth (d : ι → ℝ) (hd : ∀ i, d i * d i = 1) :
    (diagonal d)ᵀ * diagonal d = 1 ∧ diagonal d * (diagonal d)ᵀ = 1 := by
  rw [diagonal_transpose, diagonal_mul_diagonal]
  have : (fun i => d i * d i) = fun _ => (1 : ℝ) := funext hd
  rw [this]
  exact ⟨diagonal_one, diagonal_one⟩

lemma part1 (n : ℕ) (a : Option (Fin n)) (Q : Sq (Fin n) ℂ) (hQ : Qᵀ * Q = 1) :
    ∃ T : Sq (Fin n) ℝ, Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧
        (conjugate T Q)ᵀ * conjugate T Q = 1 ∧
        normal (conjugate T Q) ∧ rowOriented a (conjugate T Q) := by
  obtain ⟨T, h1, h2, hn⟩ := stepA Q hQ
  obtain ⟨d, hd, hro⟩ := stepB a (conjugate T Q)
  obtain ⟨d1, d2⟩ := diag_orth d hd
  obtain ⟨k1, k2⟩ := orth_mul T _ h1 h2 d1 d2
  refine ⟨T * diagonal d, k1, k2, conj_orth _ _ k1 k2 hQ, ?_, ?_⟩
  · rw [conj_comp]
    constructor
    · rw [conj_re, gram_conj _ _ d2]
      intro i j hij
      rw [diag_conj_apply, hn.1 hij]; simp
    · rw [conj_im, gram_conj _ _ d2]
      intro i j hij
      rw [diag_conj_apply, hn.2 hij]; simp
  · rw [conj_comp]; exact hro


section blocks
variable {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]

lemma blk_conj (T1 : Sq κ ℝ) (T2 : Sq μ ℝ) (X : Sq (κ ⊕ μ) ℝ) :
    ((fromBlocks T1 0 0 T2)ᵀ * X * fromBlocks T1 0 0 T2).toBlocks₁₁ = T1ᵀ * X.toBlocks₁₁ * T1 ∧
    ((fromBlocks T1 0 0 T2)ᵀ * X * fromBlocks T1 0 0 T2).toBlocks₂₂ = T2ᵀ * X.toBlocks₂₂ * T2 := by
  rw [← fromBlocks_toBlocks X, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp

lemma blk11_symm (H : Sq (κ ⊕ μ) ℝ) (hH : Hᵀ = H) : (H.toBlocks₁₁)ᵀ = H.toBlocks₁₁ := by
  ext i j
  exact congrFun (congrFun hH (Sum.inl i)) (Sum.inl j)

lemma blk22_symm (H : Sq (κ ⊕ μ) ℝ) (hH : Hᵀ = H) : (H.toBlocks₂₂)ᵀ = H.toBlocks₂₂ := by
  ext i j
  exact congrFun (congrFun hH (Sum.inr i)) (Sum.inr j)

lemma one_add_11 (H : Sq (κ ⊕ μ) ℝ) : (1 + H).toBlocks₁₁ = 1 + H.toBlocks₁₁ := by
  ext i j; simp [toBlocks₁₁, one_apply]

lemma one_add_22 (H : Sq (κ ⊕ μ) ℝ) : (1 + H).toBlocks₂₂ = 1 + H.toBlocks₂₂ := by
  ext i j; simp [toBlocks₂₂, one_apply]

end blocks

lemma sig_diag (p q : ℕ) : signature p q =
    diagonal (Sum.elim (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ))) := by
  rw [signature]
  ext (i | i) (j | j) <;> simp [diagonal, one_apply, apply_ite]

lemma part2 (p q : ℕ) (a : Option (Fin p ⊕ Fin q)) (Q : Sq (Fin p ⊕ Fin q) ℂ)
    (hQ : Qᵀ * Q = 1) :
    ∃ T : Sq (Fin p ⊕ Fin q) ℝ, Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧
        Tᵀ * signature p q * T = signature p q ∧
        (conjugate T Q)ᵀ * conjugate T Q = 1 ∧
        normalBlocks (conjugate T Q) ∧ rowOriented a (conjugate T Q) := by
  have hs := gram_symm (Q.map Complex.im)
  obtain ⟨T1, a1, b1, c1⟩ := spectral _ (blk11_symm _ hs)
  obtain ⟨T2, a2, b2, c2⟩ := spectral _ (blk22_symm _ hs)
  set T : Sq (Fin p ⊕ Fin q) ℝ := fromBlocks T1 0 0 T2 with hT
  have h1 : Tᵀ * T = 1 := by
    rw [hT, fromBlocks_transpose, fromBlocks_multiply, a1, a2]; simp
  have h2 : T * Tᵀ = 1 := by
    rw [hT, fromBlocks_transpose, fromBlocks_multiply, b1, b2]; simp
  have hsig : Tᵀ * signature p q * T = signature p q := by
    rw [hT, signature, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp [a1, a2]
  obtain ⟨d, hd, hro⟩ := stepB a (conjugate T Q)
  obtain ⟨d1, d2⟩ := diag_orth d hd
  obtain ⟨k1, k2⟩ := orth_mul T _ h1 h2 d1 d2
  have hG : columnGram ((conjugate T Q).map Complex.re) =
      Tᵀ * (1 + columnGram (Q.map Complex.im)) * T := by
    rw [conj_re, gram_conj _ _ h2, gram_split Q hQ]
  have hH : columnGram ((conjugate T Q).map Complex.im) =
      Tᵀ * columnGram (Q.map Complex.im) * T := by
    rw [conj_im, gram_conj _ _ h2]
  have nb : normalBlocks (conjugate T Q) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (columnGram ((conjugate T Q).map Complex.re)).toBlocks₁₁.IsDiag
      rw [hG, (blk_conj _ _ _).1, one_add_11, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, a1]
      exact isDiag_one.add c1
    · show (columnGram ((conjugate T Q).map Complex.re)).toBlocks₂₂.IsDiag
      rw [hG, (blk_conj _ _ _).2, one_add_22, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, a2]
      exact isDiag_one.add c2
    · show (columnGram ((conjugate T Q).map Complex.im)).toBlocks₁₁.IsDiag
      rw [hH, (blk_conj _ _ _).1]; exact c1
    · show (columnGram ((conjugate T Q).map Complex.im)).toBlocks₂₂.IsDiag
      rw [hH, (blk_conj _ _ _).2]; exact c2
  refine ⟨T * diagonal d, k1, k2, ?_, conj_orth _ _ k1 k2 hQ, ?_, ?_⟩
  · have e : (T * diagonal d)ᵀ * signature p q * (T * diagonal d) =
        (diagonal d)ᵀ * (Tᵀ * signature p q * T) * diagonal d := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [e, hsig, sig_diag, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [show d i * Sum.elim (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)) i * d i =
      (d i * d i) * Sum.elim (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)) i by ring, hd, one_mul]
  · rw [conj_comp]
    obtain ⟨n1, n2, n3, n4⟩ := nb
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (columnGram ((conjugate (diagonal d) (conjugate T Q)).map Complex.re)).toBlocks₁₁.IsDiag
      rw [conj_re, gram_conj _ _ d2]
      intro i j hij
      simp only [toBlocks₁₁, of_apply]
      rw [diag_conj_apply, show columnGram ((conjugate T Q).map Complex.re) (Sum.inl i) (Sum.inl j) = 0
        from n1 hij]; simp
    · show (columnGram ((conjugate (diagonal d) (conjugate T Q)).map Complex.re)).toBlocks₂₂.IsDiag
      rw [conj_re, gram_conj _ _ d2]
      intro i j hij
      simp only [toBlocks₂₂, of_apply]
      rw [diag_conj_apply, show columnGram ((conjugate T Q).map Complex.re) (Sum.inr i) (Sum.inr j) = 0
        from n2 hij]; simp
    · show (columnGram ((conjugate (diagonal d) (conjugate T Q)).map Complex.im)).toBlocks₁₁.IsDiag
      rw [conj_im, gram_conj _ _ d2]
      intro i j hij
      simp only [toBlocks₁₁, of_apply]
      rw [diag_conj_apply, show columnGram ((conjugate T Q).map Complex.im) (Sum.inl i) (Sum.inl j) = 0
        from n3 hij]; simp
    · show (columnGram ((conjugate (diagonal d) (conjugate T Q)).map Complex.im)).toBlocks₂₂.IsDiag
      rw [conj_im, gram_conj _ _ d2]
      intro i j hij
      simp only [toBlocks₂₂, of_apply]
      rw [diag_conj_apply, show columnGram ((conjugate T Q).map Complex.im) (Sum.inr i) (Sum.inr j) = 0
        from n4 hij]; simp
  · rw [conj_comp]; exact hro

noncomputable def R3 : Sq (Fin 3) ℝ := !![5/4, 0, 0; 0, 109/100, 3/25; 0, 3/25, 29/25]
noncomputable def I3 : Sq (Fin 3) ℝ := !![0, 9/20, 3/5; -9/20, 0, 0; -3/5, 0, 0]
noncomputable def Q3 : Sq (Fin 3) ℂ := Matrix.of fun i j => ⟨R3 i j, I3 i j⟩

lemma Q3_orth : Q3ᵀ * Q3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q3, R3, I3, Matrix.mul_apply, Fin.sum_univ_three, Complex.ext_iff, one_apply] <;>
    norm_num

lemma part3 (r : ℕ) : ∃ Q : Sq (Fin 3 ⊕ Fin r) ℂ, Qᵀ * Q = 1 ∧ ¬ normal Q := by
  refine ⟨fromBlocks Q3 0 0 1, ?_, ?_⟩
  · rw [fromBlocks_transpose, fromBlocks_multiply, Q3_orth]; simp
  · rintro ⟨-, h⟩
    have := h (i := Sum.inl 1) (j := Sum.inl 2) (by simp)
    simp [columnGram, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three,
      Q3, R3, I3] at this

end W268B

theorem OMA.solution : type_of% @OMA.S_mo_184406.main :=
  ⟨W268B.part1, W268B.part2, W268B.part3⟩
