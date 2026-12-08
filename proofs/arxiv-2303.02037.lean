import OMAStatements.S_arxiv_2303_02037
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02037.main := by
  intro k _ n P
  let IsAff : MvPolynomial (Fin n) k → Prop := fun p =>
    ∃ (a : k) (b : Fin n → k),
      p = MvPolynomial.C a + ∑ l, MvPolynomial.C (b l) * MvPolynomial.X l
  have hAff0 : IsAff 0 := ⟨0, fun _ => 0, by simp⟩
  have hAff1 : IsAff 1 := ⟨1, fun _ => 0, by simp⟩
  have hAffC : ∀ a : k, IsAff (MvPolynomial.C a) := fun a => ⟨a, fun _ => 0, by simp⟩
  have hAffNegX : ∀ l : Fin n, IsAff (-MvPolynomial.X l) := by
    intro l
    refine ⟨0, fun j => if j = l then -1 else 0, ?_⟩
    rw [map_zero, zero_add,
      Finset.sum_eq_single l (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ l) h)]
    simp
  have hAffAdd : ∀ {p q}, IsAff p → IsAff q → IsAff (p + q) := by
    rintro p q ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, fun j => b₁ j + b₂ j, ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  let eUnit : ∀ m : ℕ, Fin (m + 1) ≃ Unit ⊕ Fin m := fun m =>
    { toFun := Fin.cases (Sum.inl ()) Sum.inr
      invFun := Sum.elim (fun _ => 0) Fin.succ
      left_inv := fun i => Fin.cases rfl (fun _ => rfl) i
      right_inv := fun x => by rcases x with ⟨⟩ | i <;> rfl }
  let Rep : MvPolynomial (Fin n) k → Prop := fun Q =>
    ∃ (m : ℕ) (M : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) (MvPolynomial (Fin n) k)),
      (∀ i j, IsAff (M i j)) ∧
      M.det = Q ∧
      (M.submatrix Sum.inr Sum.inr).det = 1
  have hRep : Rep P := by
    refine MvPolynomial.induction_on P ?_ ?_ ?_
    · intro a
      refine ⟨0, Matrix.fromBlocks (Matrix.of fun _ _ => MvPolynomial.C a)
        (0 : Matrix Unit (Fin 0) (MvPolynomial (Fin n) k))
        (0 : Matrix (Fin 0) Unit (MvPolynomial (Fin n) k))
        (0 : Matrix (Fin 0) (Fin 0) (MvPolynomial (Fin n) k)), ?_, ?_, ?_⟩
      · intro i j
        rcases i with ⟨⟩ | i
        · rcases j with ⟨⟩ | j
          · exact hAffC a
          · exact hAff0
        · exact Fin.elim0 i
      · rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique, Matrix.det_isEmpty, mul_one]; rfl
      · exact Matrix.det_isEmpty
    · rintro p q ⟨m₁, M₁, hA₁, hdet₁, hB₁⟩ ⟨m₂, M₂, hA₂, hdet₂, hB₂⟩
      let a₁ := M₁ (Sum.inl ()) (Sum.inl ())
      let a₂ := M₂ (Sum.inl ()) (Sum.inl ())
      let r₁ : Fin m₁ → MvPolynomial (Fin n) k := fun j => M₁ (Sum.inl ()) (Sum.inr j)
      let r₂ : Fin m₂ → MvPolynomial (Fin n) k := fun j => M₂ (Sum.inl ()) (Sum.inr j)
      let c₁ : Fin m₁ → MvPolynomial (Fin n) k := fun i => M₁ (Sum.inr i) (Sum.inl ())
      let c₂ : Fin m₂ → MvPolynomial (Fin n) k := fun i => M₂ (Sum.inr i) (Sum.inl ())
      let B₁ := M₁.submatrix Sum.inr Sum.inr
      let B₂ := M₂.submatrix Sum.inr Sum.inr
      let K : Matrix (Unit ⊕ (Fin m₁ ⊕ Fin m₂)) (Unit ⊕ (Fin m₁ ⊕ Fin m₂))
          (MvPolynomial (Fin n) k) :=
        Matrix.fromBlocks
          (Matrix.of fun _ _ => a₁ + a₂)
          (Matrix.of fun _ => Sum.elim r₁ r₂)
          (Matrix.of fun i _ => Sum.elim c₁ c₂ i)
          (Matrix.fromBlocks B₁ 0 0 B₂)
      have hKAff : ∀ i j, IsAff (K i j) := by
        intro i j
        rcases i with ⟨⟩ | (i | i) <;> rcases j with ⟨⟩ | (j | j)
        · exact hAffAdd (hA₁ _ _) (hA₂ _ _)
        · exact hA₁ _ _
        · exact hA₂ _ _
        · exact hA₁ _ _
        · exact hA₁ _ _
        · exact hAff0
        · exact hA₂ _ _
        · exact hAff0
        · exact hA₂ _ _
      have hKdet : K.det = p + q := by
        let u₁ : Unit ⊕ (Fin m₁ ⊕ Fin m₂) → MvPolynomial (Fin n) k :=
          Sum.elim (fun _ => a₁) (Sum.elim r₁ 0)
        let u₂ : Unit ⊕ (Fin m₁ ⊕ Fin m₂) → MvPolynomial (Fin n) k :=
          Sum.elim (fun _ => a₂) (Sum.elim 0 r₂)
        have hK_upd : K = K.updateRow (Sum.inl ()) (u₁ + u₂) := by
          ext i j
          rcases i with ⟨⟩ | (i | i) <;> rcases j with ⟨⟩ | (j | j) <;>
            simp [K, u₁, u₂, Matrix.updateRow_apply]
        rw [hK_upd, Matrix.det_updateRow_add]
        have h1 : (K.updateRow (Sum.inl ()) u₁).det = p := by
          let e₁ : (Unit ⊕ Fin m₁) ⊕ Fin m₂ ≃ Unit ⊕ (Fin m₁ ⊕ Fin m₂) :=
            Equiv.sumAssoc Unit (Fin m₁) (Fin m₂)
          have hM : (K.updateRow (Sum.inl ()) u₁).submatrix e₁ e₁ =
              Matrix.fromBlocks M₁ (0 : Matrix (Unit ⊕ Fin m₁) (Fin m₂) (MvPolynomial (Fin n) k))
                (Matrix.of fun i => Sum.elim (fun _ => c₂ i) 0) B₂ := by
            ext i j
            rcases i with (⟨⟩ | i) | i <;> rcases j with (⟨⟩ | j) | j <;>
              simp [K, u₁, e₁, a₁, r₁, c₁, B₁, c₂, B₂, Matrix.updateRow_apply]
          rw [← Matrix.det_submatrix_equiv_self e₁, hM, Matrix.det_fromBlocks_zero₁₂,
            hdet₁, hB₂, mul_one]
        have h2 : (K.updateRow (Sum.inl ()) u₂).det = q := by
          let e₂ : (Unit ⊕ Fin m₂) ⊕ Fin m₁ ≃ Unit ⊕ (Fin m₁ ⊕ Fin m₂) :=
            (Equiv.sumAssoc Unit (Fin m₂) (Fin m₁)).trans
              (Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumComm (Fin m₂) (Fin m₁)))
          have hM : (K.updateRow (Sum.inl ()) u₂).submatrix e₂ e₂ =
              Matrix.fromBlocks M₂ (0 : Matrix (Unit ⊕ Fin m₂) (Fin m₁) (MvPolynomial (Fin n) k))
                (Matrix.of fun i => Sum.elim (fun _ => c₁ i) 0) B₁ := by
            ext i j
            rcases i with (⟨⟩ | i) | i <;> rcases j with (⟨⟩ | j) | j <;>
              simp [K, u₂, e₂, a₂, r₂, c₂, B₂, c₁, B₁, Matrix.updateRow_apply]
          rw [← Matrix.det_submatrix_equiv_self e₂, hM, Matrix.det_fromBlocks_zero₁₂,
            hdet₂, hB₁, mul_one]
        rw [h1, h2]
      let e : Unit ⊕ Fin (m₁ + m₂) ≃ Unit ⊕ (Fin m₁ ⊕ Fin m₂) :=
        Equiv.sumCongr (Equiv.refl Unit) finSumFinEquiv.symm
      refine ⟨m₁ + m₂, K.submatrix e e, fun i j => hKAff (e i) (e j), ?_, ?_⟩
      · rw [Matrix.det_submatrix_equiv_self, hKdet]
      · have hsub : (K.submatrix e e).submatrix Sum.inr Sum.inr =
            (Matrix.fromBlocks B₁ 0 0 B₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
          ext i j
          simp [K, e]
        rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
          hB₁, hB₂, mul_one]
    · rintro p l ⟨m, M, hA, hdet, hB⟩
      let S : Matrix (Unit ⊕ (Unit ⊕ Fin m)) (Unit ⊕ (Unit ⊕ Fin m))
          (MvPolynomial (Fin n) k) :=
        Matrix.fromBlocks
          (Matrix.of fun _ _ : Unit => -MvPolynomial.X l)
          (0 : Matrix Unit (Unit ⊕ Fin m) (MvPolynomial (Fin n) k))
          (Matrix.of fun i _ => Sum.elim (fun _ => (1 : MvPolynomial (Fin n) k)) (fun _ => 0) i)
          M
      have hSAff : ∀ i j, IsAff (S i j) := by
        intro i j
        rcases i with ⟨⟩ | (⟨⟩ | i) <;> rcases j with ⟨⟩ | (⟨⟩ | j)
        · exact hAffNegX l
        · exact hAff0
        · exact hAff0
        · exact hAff1
        · exact hA _ _
        · exact hA _ _
        · exact hAff0
        · exact hA _ _
        · exact hA _ _
      let σ : Equiv.Perm (Unit ⊕ (Unit ⊕ Fin m)) :=
        Equiv.swap (Sum.inl ()) (Sum.inr (Sum.inl ()))
      let M' := S.submatrix id σ
      have hM'det : M'.det = p * MvPolynomial.X l := by
        have hne : (Sum.inl () : Unit ⊕ (Unit ⊕ Fin m)) ≠ Sum.inr (Sum.inl ()) := by simp
        have hSdet : S.det = (-MvPolynomial.X l) * p := by
          rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique, hdet]; rfl
        dsimp only [M']
        rw [Matrix.det_permute' σ S, Equiv.Perm.sign_swap hne, hSdet]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        ring
      have hM'sub : (M'.submatrix Sum.inr Sum.inr).det = 1 := by
        have heq : M'.submatrix Sum.inr Sum.inr =
            Matrix.fromBlocks
              (Matrix.of fun _ _ : Unit => (1 : MvPolynomial (Fin n) k))
              (Matrix.of fun _ j => M (Sum.inl ()) (Sum.inr j))
              (0 : Matrix (Fin m) Unit (MvPolynomial (Fin n) k))
              (M.submatrix Sum.inr Sum.inr) := by
          ext i j
          rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;>
            simp [M', S, σ, Equiv.swap_apply_def]
        rw [heq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique, hB, mul_one]; rfl
      let e : Unit ⊕ Fin (m + 1) ≃ Unit ⊕ (Unit ⊕ Fin m) :=
        Equiv.sumCongr (Equiv.refl Unit) (eUnit m)
      refine ⟨m + 1, M'.submatrix e e, fun i j => hSAff (e i) (σ (e j)), ?_, ?_⟩
      · rw [Matrix.det_submatrix_equiv_self, hM'det]
      · have hsub : (M'.submatrix e e).submatrix Sum.inr Sum.inr =
            (M'.submatrix Sum.inr Sum.inr).submatrix (eUnit m) (eUnit m) := by
          ext i j
          simp [e]
        rw [hsub, Matrix.det_submatrix_equiv_self, hM'sub]
  rcases hRep with ⟨m, M, hA, hdet, _⟩
  refine ⟨m + 1, M.submatrix (eUnit m) (eUnit m), fun i j => hA _ _, ?_⟩
  rw [Matrix.det_submatrix_equiv_self, hdet]
