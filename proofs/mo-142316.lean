import OMAStatements.S_mo_142316

theorem OMA.solution : type_of% @OMA.S_mo_142316.main := by
  intro k hk
  let X := {T : Fin k × Fin k ≃ Fin (k * k) // Monotone T}
  let a : Fin k × Fin k := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let b : Fin k × Fin k := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have hab : a ≠ b := by
    intro h
    have := congrArg (fun z : Fin k × Fin k => (z.1 : ℕ)) h
    simp [a, b] at this
  let σ : X → X := fun T => ⟨(Equiv.prodComm _ _).trans T.1, fun x y hxy => T.2 (by
    show x.swap ≤ y.swap
    exact Prod.swap_le_swap.mpr hxy)⟩
  have hσa : ∀ T : X, (σ T).1 a = T.1 b := fun T => rfl
  have hσb : ∀ T : X, (σ T).1 b = T.1 a := fun T => rfl
  have σσ : ∀ T : X, σ (σ T) = T := by
    intro T
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  let p : X → Prop := fun T => T.1 a < T.1 b
  have hne : ∀ T : X, T.1 a ≠ T.1 b := fun T h => hab (T.1.injective h)
  have h1 : ∀ T : X, ¬ p T → p (σ T) := by
    intro T hT
    show (σ T).1 a < (σ T).1 b
    rw [hσa, hσb]
    rcases lt_or_gt_of_ne (hne T) with h | h
    · exact absurd h hT
    · exact h
  have h2 : ∀ T : X, p T → ¬ p (σ T) := by
    intro T hT h
    have h' : T.1 b < T.1 a := by rw [← hσa, ← hσb]; exact h
    exact lt_asymm hT h'
  let e' : {T : X // ¬ p T} ≃ {T : X // p T} :=
    { toFun := fun T => ⟨σ T.1, h1 T.1 T.2⟩
      invFun := fun T => ⟨σ T.1, h2 T.1 T.2⟩
      left_inv := fun T => Subtype.ext (σσ T.1)
      right_inv := fun T => Subtype.ext (σσ T.1) }
  let e : X ≃ {T : X // p T} ⊕ {T : X // p T} :=
    (Equiv.sumCompl p).symm.trans (Equiv.sumCongr (Equiv.refl _) e')
  by_cases hY : Finite {T : X // p T}
  · rw [Nat.card_congr e, Nat.card_sum]
    exact ⟨_, rfl⟩
  · have hYi : Infinite {T : X // p T} := not_finite_iff_infinite.mp hY
    have : Infinite X := Infinite.of_injective (fun y : {T : X // p T} => y.1) Subtype.val_injective
    rw [Nat.card_eq_zero_of_infinite]
    exact ⟨0, rfl⟩
