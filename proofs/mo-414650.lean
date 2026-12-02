import OMAStatements.S_mo_414650

open OMA.S_mo_414650

theorem OMA.solution : type_of% @OMA.S_mo_414650.main := by
  intro n
  let T := {B : OrthogonalTernary (n + 1) // ∀ j, B.val 0 j = 0 ∨ B.val 0 j = 1}
  let D := (Fin (n + 1) → Fin 2) × (Fin n → Fin (n + 1) → Fin 3)
  let f : T → D := fun B =>
    (fun j => if B.1.val 0 j = 0 then 0 else 1,
     fun i j => if B.1.val i.succ j = -1 then 0 else if B.1.val i.succ j = 0 then 1 else 2)
  have hf_inj : Function.Injective f := by
    intro B1 B2 h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    refine Fin.cases ?_ ?_ i
    · have hj := congrFun h1 j
      dsimp [f] at hj
      rcases B1.2 j with hB1 | hB1 <;> rcases B2.2 j with hB2 | hB2 <;>
        simp [hB1, hB2] at hj
      · rw [hB1, hB2]
      · rw [hB1, hB2]
    · intro k
      have hk := congrFun (congrFun h2 k) j
      dsimp [f] at hk
      rcases B1.1.prop.1 k.succ j with hB1 | hB1 | hB1 <;>
        rcases B2.1.prop.1 k.succ j with hB2 | hB2 | hB2
      · rw [hB1, hB2]
      · norm_num [hB1, hB2] at hk
      · norm_num [hB1, hB2] at hk; exact absurd hk (by decide)
      · norm_num [hB1, hB2] at hk
      · rw [hB1, hB2]
      · norm_num [hB1, hB2] at hk; exact absurd hk (by decide)
      · norm_num [hB1, hB2] at hk; exact absurd hk (by decide)
      · norm_num [hB1, hB2] at hk; exact absurd hk (by decide)
      · rw [hB1, hB2]
  have : Finite T := Finite.of_injective f hf_inj
  let g : T → Quot (@SignedPermutation (n + 1)) := fun B => Quot.mk _ B.1
  have hg_surj : Function.Surjective g := by
    intro q
    refine Quot.inductionOn q fun A => ?_
    let t : Fin (n + 1) → ℚ := fun j => if A.val 0 j = -1 then -1 else 1
    have ht : ∀ j, t j = 1 ∨ t j = -1 := by
      intro j
      dsimp [t]
      split_ifs <;> simp
    let Bmat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := A.val * Matrix.diagonal t
    have hBmat_entry : ∀ i j, Bmat i j = A.val i j * t j := by
      intro i j
      simp [Bmat, Matrix.mul_diagonal]
    have hB_tern : ∀ i j, Bmat i j = -1 ∨ Bmat i j = 0 ∨ Bmat i j = 1 := by
      intro i j
      rw [hBmat_entry]
      rcases A.prop.1 i j with hA | hA | hA <;> rcases ht j with htj | htj <;> simp [hA, htj]
    have hB_det : Bmat.det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_diagonal]
      refine mul_ne_zero A.prop.2.1 (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      rcases ht j with htj | htj <;> simp [htj]
    have hB_orth : ∀ i j, i ≠ j → ∑ k, Bmat i k * Bmat j k = 0 := by
      intro i j hij
      have h_sq : ∀ k, t k * t k = 1 := by
        intro k
        rcases ht k with htk | htk <;> simp [htk]
      calc ∑ k, Bmat i k * Bmat j k
          = ∑ k, A.val i k * A.val j k * (t k * t k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hBmat_entry, hBmat_entry]
              ring
        _ = ∑ k, A.val i k * A.val j k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [h_sq k, mul_one]
        _ = 0 := A.prop.2.2 i j hij
    let B : OrthogonalTernary (n + 1) := ⟨Bmat, hB_tern, hB_det, hB_orth⟩
    have hB_row0 : ∀ j, B.val 0 j = 0 ∨ B.val 0 j = 1 := by
      intro j
      change Bmat 0 j = 0 ∨ Bmat 0 j = 1
      rw [hBmat_entry]
      dsimp [t]
      rcases A.prop.1 0 j with hA | hA | hA <;> norm_num [hA]
    refine ⟨⟨B, hB_row0⟩, ?_⟩
    apply Eq.symm
    apply Quot.sound
    refine ⟨Equiv.refl _, Equiv.refl _, fun _ => 1, t, fun _ => Or.inl rfl, ht, ?_⟩
    intro i j
    change Bmat i j = 1 * A.val i j * t j
    rw [hBmat_entry, one_mul]
  have h1 : Nat.card (Quot (@SignedPermutation (n + 1))) ≤ Nat.card T :=
    Nat.card_le_card_of_injective (Function.surjInv hg_surj) (Function.injective_surjInv hg_surj)
  have h2 : Nat.card T ≤ Nat.card D :=
    Nat.card_le_card_of_injective f hf_inj
  have h3 : Nat.card D = 2 ^ (n + 1) * 3 ^ (n * (n + 1)) := by
    dsimp [D]
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, ← pow_mul, mul_comm n (n + 1)]
  exact h1.trans (h2.trans_eq h3)
