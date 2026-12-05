import OMAStatements.S_mo_204685

open OMA.S_mo_204685

lemma OMA.adjoint_one_mo204685 {k : Type*} [Field k] {n : ℕ}
    (x : Matrix (Fin n) (Fin n) k) : adjoint 1 x = x := by
  change ConjAct.toConjAct (1 : Matrix.GeneralLinearGroup (Fin n) k) • x = x
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204685.main) := by
  intro h
  let G := ULift (Multiplicative (ℚ × ℚ))
  let k := ULift ℚ
  let M := Matrix (Fin 2) (Fin 2) k
  let ρ : G →* Matrix.GeneralLinearGroup (Fin 2) k := 1
  let u : G → M := fun g _ j =>
    ULift.up (if j = 0 then (Multiplicative.toAdd g.down).1 else (Multiplicative.toAdd g.down).2)
  have hA (g : G) : adjoint (ρ g) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact OMA.adjoint_one_mo204685 x
  have hu : ∀ σ τ : G, u (σ * τ) = u σ + adjoint (ρ σ) (u τ) := by
    intro σ τ
    rw [hA, LinearMap.id_apply]
    apply Matrix.ext
    intro i j
    change u (σ * τ) i j = u σ i j + u τ i j
    dsimp only [u]
    split_ifs <;> rfl
  obtain ⟨f, hf⟩ := h G k 2 ρ u hu
  change ∀ σ τ, (2 : ℤ) • TensorProduct.tmul ℤ (u σ) (adjoint (ρ σ) (u τ)) =
    TensorProduct.map (adjoint (ρ σ)) (adjoint (ρ σ)) (f τ) - f (σ * τ) + f σ at hf
  simp only [hA, LinearMap.id_apply, TensorProduct.map_id] at hf
  let g : G := ULift.up (Multiplicative.ofAdd (1, 0))
  let t : G := ULift.up (Multiplicative.ofAdd (0, 1))
  have heq : (2 : ℤ) • TensorProduct.tmul ℤ (u g) (u t) =
      (2 : ℤ) • TensorProduct.tmul ℤ (u t) (u g) := by
    rw [hf g t, hf t g, mul_comm t g]
    abel
  let L : TensorProduct ℤ M M →ₗ[ℤ] k := TensorProduct.lift
    (LinearMap.mk₂ ℤ (fun x y : M => x 0 0 * y 0 1)
      (by
        intro x x' y
        change (x 0 0 + x' 0 0) * y 0 1 = _
        exact add_mul _ _ _)
      (by
        intro a x y
        change (a • x 0 0) * y 0 1 = a • (x 0 0 * y 0 1)
        simp only [zsmul_eq_mul, mul_assoc])
      (by
        intro x y y'
        change x 0 0 * (y 0 1 + y' 0 1) = _
        exact mul_add _ _ _)
      (by
        intro a x y
        change x 0 0 * (a • y 0 1) = a • (x 0 0 * y 0 1)
        rw [zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]))
  have hL (x y : M) : L (TensorProduct.tmul ℤ x y) = x 0 0 * y 0 1 := by
    exact TensorProduct.lift.tmul x y
  have he := congrArg L heq
  change L ((2 : ℤ) • TensorProduct.tmul ℤ (u g) (u t)) =
    L ((2 : ℤ) • TensorProduct.tmul ℤ (u t) (u g)) at he
  simp only [map_zsmul, hL] at he
  have hQ := congrArg (fun a : k => a.down) he
  change (2 : ℤ) • ((1 : ℚ) * 1) = (2 : ℤ) • ((0 : ℚ) * 0) at hQ
  norm_num at hQ
