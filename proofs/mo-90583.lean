import OMAStatements.S_mo_90583
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace OMA.S_mo_90583

open scoped TensorProduct

noncomputable section

private abbrev Functions (Γ : Type*) := Γ →₀ ℂ

private instance {Γ : Type*} : IsScalarTower ℂ (Functions Γ) (Functions Γ) where
  smul_assoc r a b := by
    change (r • a) * b = r • (a * b)
    apply Finsupp.ext
    intro x
    simp [smul_eq_mul, mul_assoc]

private instance {Γ : Type*} : SMulCommClass ℂ (Functions Γ) (Functions Γ) where
  smul_comm r a b := by
    change r • (a * b) = a * (r • b)
    apply Finsupp.ext
    intro x
    simp [smul_eq_mul, mul_left_comm]

private def pairCoords (Γ : Type*) :
    TensorSquare (Functions Γ) ≃ₗ[ℂ] Functions (Γ × Γ) :=
  finsuppTensorFinsuppLid ℂ ℂ Γ Γ

private theorem pairCoords_tmul {Γ : Type*} (a b : Functions Γ) (x y : Γ) :
    pairCoords Γ (a ⊗ₜ[ℂ] b) (x, y) = a x * b y :=
  finsuppTensorFinsuppLid_apply_apply ℂ ℂ Γ Γ a b x y

private def reindex {ι : Type*} (e : ι ≃ ι) : Functions ι ≃ₗ[ℂ] Functions ι :=
  Finsupp.lcongr e.symm (LinearEquiv.refl ℂ ℂ)

private theorem reindex_apply {ι : Type*} (e : ι ≃ ι) (a : Functions ι) (i : ι) :
    reindex e a i = a (e i) := rfl

private def translate {Γ : Type*} [AddCommGroup Γ] (x : Γ) : Γ ≃ Γ where
  toFun y := x + y
  invFun y := y - x
  left_inv y := by
    change x + y - x = y
    rw [add_comm x y]
    simp
  right_inv y := by
    change x + (y - x) = y
    rw [add_comm]
    simp

private def shearFirst (Γ : Type*) [AddCommGroup Γ] : (Γ × Γ) ≃ (Γ × Γ) where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

private def shearSecond (Γ : Type*) [AddCommGroup Γ] : (Γ × Γ) ≃ (Γ × Γ) where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by simp [sub_eq_add_neg]
  right_inv p := by simp [sub_eq_add_neg]

private def firstCanonical (Γ : Type*) [AddCommGroup Γ] :
    TensorSquare (Functions Γ) ≃ₗ[ℂ] TensorSquare (Functions Γ) :=
  (pairCoords Γ).trans ((reindex (shearFirst Γ)).trans (pairCoords Γ).symm)

private def secondCanonical (Γ : Type*) [AddCommGroup Γ] :
    TensorSquare (Functions Γ) ≃ₗ[ℂ] TensorSquare (Functions Γ) :=
  (pairCoords Γ).trans ((reindex (shearSecond Γ)).trans (pairCoords Γ).symm)

private theorem firstCanonical_apply {Γ : Type*} [AddCommGroup Γ]
    (t : TensorSquare (Functions Γ)) (x y : Γ) :
    pairCoords Γ (firstCanonical Γ t) (x, y) = pairCoords Γ t (x + y, y) := by
  simp [firstCanonical, reindex_apply, shearFirst]

private theorem secondCanonical_apply {Γ : Type*} [AddCommGroup Γ]
    (t : TensorSquare (Functions Γ)) (x y : Γ) :
    pairCoords Γ (secondCanonical Γ t) (x, y) = pairCoords Γ t (x, x + y) := by
  simp [secondCanonical, reindex_apply, shearSecond]

/-- In pair coordinates, the two actions of the coproduct are pointwise multiplication. -/
private def delta {Γ : Type*} [AddCommGroup Γ] :
    Functions Γ →ₗ[ℂ] TensorSquare (Functions Γ) →ₗ[ℂ] TensorSquare (Functions Γ) :=
  LinearMap.mk₂ ℂ
    (fun a t => (pairCoords Γ).symm ((fun p : Γ × Γ => a (p.1 + p.2)) • pairCoords Γ t))
    (by
      intro a b t
      apply (pairCoords Γ).injective
      apply Finsupp.ext
      intro p
      simp [add_mul])
    (by
      intro r a t
      apply (pairCoords Γ).injective
      apply Finsupp.ext
      intro p
      simp [smul_eq_mul, mul_assoc])
    (by
      intro a s t
      apply (pairCoords Γ).injective
      apply Finsupp.ext
      intro p
      simp [mul_add])
    (by
      intro r a t
      apply (pairCoords Γ).injective
      apply Finsupp.ext
      intro p
      simp [smul_eq_mul, mul_left_comm])

private theorem delta_apply {Γ : Type*} [AddCommGroup Γ]
    (a : Functions Γ) (t : TensorSquare (Functions Γ)) (x y : Γ) :
    pairCoords Γ (delta a t) (x, y) = a (x + y) * pairCoords Γ t (x, y) := by
  change pairCoords Γ ((pairCoords Γ).symm _) (x, y) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem pairCoords_tensorMul {Γ : Type*}
    (s t : TensorSquare (Functions Γ)) (x y : Γ) :
    pairCoords Γ (tensorMul s t) (x, y) = pairCoords Γ s (x, y) * pairCoords Γ t (x, y) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb, add_mul]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp [hs, ht, mul_add]
    | tmul c d =>
      simp [tensorMul, pairCoords_tmul]
      ac_rfl

private theorem pairCoords_mulFirst {Γ : Type*}
    (a : Functions Γ) (t : TensorSquare (Functions Γ)) (x y : Γ) :
    pairCoords Γ (TensorProduct.map (LinearMap.mul ℂ (Functions Γ) a) LinearMap.id t) (x, y) =
      a x * pairCoords Γ t (x, y) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp [hs, ht, mul_add]
  | tmul b c => simp [pairCoords_tmul, mul_assoc]

private theorem pairCoords_mulSecond {Γ : Type*}
    (a : Functions Γ) (t : TensorSquare (Functions Γ)) (x y : Γ) :
    pairCoords Γ (TensorProduct.map LinearMap.id (LinearMap.mul ℂ (Functions Γ) a) t) (x, y) =
      a y * pairCoords Γ t (x, y) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp [hs, ht, mul_add]
  | tmul b c => simp [pairCoords_tmul, mul_left_comm]

private theorem nondegenerate {Γ : Type*} (a : Functions Γ)
    (h : ∀ b : Functions Γ, a * b = 0) : a = 0 := by
  classical
  apply Finsupp.ext
  intro x
  have hx := congrArg (fun f : Functions Γ => f x) (h (Finsupp.single x 1))
  simpa using hx

private theorem delta_span {Γ : Type*} [AddCommGroup Γ] :
    Submodule.span ℂ {z | ∃ (a : Functions Γ) (t : TensorSquare (Functions Γ)), delta a t = z} = ⊤ := by
  classical
  apply eq_top_iff.mpr
  intro t _
  apply Submodule.subset_span
  let support := (pairCoords Γ t).support.image (fun p : Γ × Γ => p.1 + p.2)
  let a : Functions Γ := Finsupp.onFinset support (fun x => if x ∈ support then 1 else 0)
    (by
      intro x hx
      by_contra hn
      simp [hn] at hx)
  refine ⟨a, t, (pairCoords Γ).injective (Finsupp.ext fun ⟨x, y⟩ => ?_)⟩
  rw [delta_apply]
  by_cases h : pairCoords Γ t (x, y) = 0
  · simp [h]
  · have hs : x + y ∈ support :=
      Finset.mem_image.mpr ⟨(x, y), Finsupp.mem_support_iff.mpr h, rfl⟩
    simp [a, hs]

private def leftTripleCoords (Γ : Type*) :
    (TensorSquare (Functions Γ) ⊗[ℂ] Functions Γ) ≃ₗ[ℂ] Functions ((Γ × Γ) × Γ) :=
  (TensorProduct.congr (pairCoords Γ) (LinearEquiv.refl ℂ (Functions Γ))).trans
    (finsuppTensorFinsuppLid ℂ ℂ (Γ × Γ) Γ)

private def rightTripleCoords (Γ : Type*) :
    (Functions Γ ⊗[ℂ] TensorSquare (Functions Γ)) ≃ₗ[ℂ] Functions (Γ × (Γ × Γ)) :=
  (TensorProduct.congr (LinearEquiv.refl ℂ (Functions Γ)) (pairCoords Γ)).trans
    (finsuppTensorFinsuppLid ℂ ℂ Γ (Γ × Γ))

private theorem leftTripleCoords_tmul {Γ : Type*}
    (t : TensorSquare (Functions Γ)) (a : Functions Γ) (x y z : Γ) :
    leftTripleCoords Γ (t ⊗ₜ[ℂ] a) ((x, y), z) = pairCoords Γ t (x, y) * a z := by
  simp [leftTripleCoords, finsuppTensorFinsuppLid_apply_apply, smul_eq_mul]

private theorem rightTripleCoords_tmul {Γ : Type*}
    (a : Functions Γ) (t : TensorSquare (Functions Γ)) (x y z : Γ) :
    rightTripleCoords Γ (a ⊗ₜ[ℂ] t) (x, (y, z)) = a x * pairCoords Γ t (y, z) := by
  simp [rightTripleCoords, finsuppTensorFinsuppLid_apply_apply, smul_eq_mul]

private theorem tripleCoords_assoc {Γ : Type*}
    (t : TensorSquare (Functions Γ) ⊗[ℂ] Functions Γ) (x y z : Γ) :
    rightTripleCoords Γ (TensorProduct.assoc ℂ (Functions Γ) (Functions Γ) (Functions Γ) t)
        (x, (y, z)) = leftTripleCoords Γ t ((x, y), z) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul t c =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [TensorProduct.add_tmul, ha, hb]
    | tmul a b =>
      simp [leftTripleCoords_tmul, rightTripleCoords_tmul, pairCoords_tmul, mul_assoc]

private theorem tripleCoords_first {Γ : Type*} [AddCommGroup Γ]
    (t : Functions Γ ⊗[ℂ] TensorSquare (Functions Γ)) (x y z : Γ) :
    rightTripleCoords Γ (TensorProduct.map LinearMap.id (firstCanonical Γ).toLinearMap t)
        (x, (y, z)) = rightTripleCoords Γ t (x, (y + z, z)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a b => simp [rightTripleCoords_tmul, firstCanonical_apply]

private theorem tripleCoords_second {Γ : Type*} [AddCommGroup Γ]
    (t : TensorSquare (Functions Γ) ⊗[ℂ] Functions Γ) (x y z : Γ) :
    leftTripleCoords Γ (TensorProduct.map (secondCanonical Γ).toLinearMap LinearMap.id t)
        ((x, y), z) = leftTripleCoords Γ t ((x, x + y), z) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a b => simp [leftTripleCoords_tmul, secondCanonical_apply]

private theorem covered_coassociative {Γ : Type*} [AddCommGroup Γ] (a b c : Functions Γ) :
    (TensorProduct.assoc ℂ (Functions Γ) (Functions Γ) (Functions Γ))
      (TensorProduct.map (secondCanonical Γ).toLinearMap LinearMap.id
        ((TensorProduct.assoc ℂ (Functions Γ) (Functions Γ) (Functions Γ)).symm
          (a ⊗ₜ[ℂ] firstCanonical Γ (b ⊗ₜ[ℂ] c)))) =
    TensorProduct.map LinearMap.id (firstCanonical Γ).toLinearMap
      ((TensorProduct.assoc ℂ (Functions Γ) (Functions Γ) (Functions Γ))
        (secondCanonical Γ (a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c)) := by
  apply (rightTripleCoords Γ).injective
  apply Finsupp.ext
  rintro ⟨x, y, z⟩
  rw [tripleCoords_assoc, tripleCoords_second, tripleCoords_first, tripleCoords_assoc,
    ← tripleCoords_assoc, LinearEquiv.apply_symm_apply]
  simp [leftTripleCoords_tmul, rightTripleCoords_tmul, pairCoords_tmul,
    firstCanonical_apply, secondCanonical_apply, add_assoc, mul_assoc]

/-- The counting integral is the sum of the values of a finitely supported function. -/
private def integral (Γ : Type*) : Functions Γ →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun _ : Γ => (1 : ℂ))

private theorem integral_ne {Γ : Type*} [Nonempty Γ] : integral Γ ≠ 0 := by
  classical
  obtain ⟨x⟩ := ‹Nonempty Γ›
  intro h
  have hx := LinearMap.congr_fun h (Finsupp.single x 1)
  simp [integral, Finsupp.linearCombination_single] at hx

private theorem integral_reindex {Γ : Type*} (e : Γ ≃ Γ) (a : Functions Γ) :
    integral Γ (reindex e a) = integral Γ a := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single x c => simp [integral, reindex, Finsupp.linearCombination_single]

private theorem sliceRight_apply {Γ : Type*} [DecidableEq Γ] (φ : Functions Γ →ₗ[ℂ] ℂ)
    (t : TensorSquare (Functions Γ)) (x : Γ) :
    sliceRight φ t x =
      φ (TensorProduct.finsuppScalarLeft ℂ (Functions Γ) Γ t x) := by
  induction t using TensorProduct.induction_on with
  | zero => simp [sliceRight]
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
  | tmul a b => simp [sliceRight, smul_eq_mul, mul_comm]

private theorem sliceLeft_apply {Γ : Type*} [DecidableEq Γ] (φ : Functions Γ →ₗ[ℂ] ℂ)
    (t : TensorSquare (Functions Γ)) (y : Γ) :
    sliceLeft φ t y =
      φ (TensorProduct.finsuppScalarRight ℂ ℂ (Functions Γ) Γ t y) := by
  induction t using TensorProduct.induction_on with
  | zero => simp [sliceLeft]
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
  | tmul a b => simp [sliceLeft, smul_eq_mul, mul_comm]

private theorem row_apply {Γ : Type*} [DecidableEq Γ] (t : TensorSquare (Functions Γ)) (x y : Γ) :
    TensorProduct.finsuppScalarLeft ℂ (Functions Γ) Γ t x y = pairCoords Γ t (x, y) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
  | tmul a b => simp [pairCoords_tmul, smul_eq_mul]

private theorem col_apply {Γ : Type*} [DecidableEq Γ] (t : TensorSquare (Functions Γ)) (x y : Γ) :
    TensorProduct.finsuppScalarRight ℂ ℂ (Functions Γ) Γ t y x = pairCoords Γ t (x, y) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
  | tmul a b => simp [pairCoords_tmul, smul_eq_mul, mul_comm]

private theorem leftInvariant {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] (a b : Functions Γ) :
    sliceRight (integral Γ) (secondCanonical Γ (b ⊗ₜ[ℂ] a)) = integral Γ a • b := by
  apply Finsupp.ext
  intro x
  rw [sliceRight_apply]
  have row : TensorProduct.finsuppScalarLeft ℂ (Functions Γ) Γ
      (secondCanonical Γ (b ⊗ₜ[ℂ] a)) x = b x • reindex (translate x) a := by
    apply Finsupp.ext
    intro y
    rw [row_apply, secondCanonical_apply, pairCoords_tmul]
    rfl
  rw [row, map_smul, integral_reindex]
  exact mul_comm _ _

private theorem rightInvariant {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] (a b : Functions Γ) :
    sliceLeft (integral Γ) (firstCanonical Γ (a ⊗ₜ[ℂ] b)) = integral Γ a • b := by
  apply Finsupp.ext
  intro y
  rw [sliceLeft_apply]
  have col : TensorProduct.finsuppScalarRight ℂ ℂ (Functions Γ) Γ
      (firstCanonical Γ (a ⊗ₜ[ℂ] b)) y = b y • reindex (translate y) a := by
    apply Finsupp.ext
    intro x
    rw [col_apply, firstCanonical_apply, pairCoords_tmul, Finsupp.smul_apply, reindex_apply]
    change a (x + y) * b y = b y * a (y + x)
    rw [add_comm x y, mul_comm]
  rw [col, map_smul, integral_reindex]
  exact mul_comm _ _

/-- Van Daele's algebraic quantum group of finitely supported functions on an abelian group. -/
private def functionQuantumGroup (Γ : Type*) [AddCommGroup Γ] [DecidableEq Γ] :
    AlgebraicQuantumGroup (Functions Γ) where
  nondegenerateLeft := nondegenerate
  nondegenerateRight a h := nondegenerate a fun b => mul_comm b a ▸ h b
  leftAction := delta
  rightAction := delta
  leftMultiplier a t s := by
    apply (pairCoords Γ).injective
    apply Finsupp.ext
    rintro ⟨x, y⟩
    simp [delta_apply, pairCoords_tensorMul, mul_assoc]
  rightMultiplier a t s := by
    apply (pairCoords Γ).injective
    apply Finsupp.ext
    rintro ⟨x, y⟩
    simp [delta_apply, pairCoords_tensorMul, mul_left_comm]
  compatible a t s := by
    apply (pairCoords Γ).injective
    apply Finsupp.ext
    rintro ⟨x, y⟩
    simp [delta_apply, pairCoords_tensorMul, mul_assoc, mul_left_comm]
  leftMultiplicative a b t := by
    apply (pairCoords Γ).injective
    apply Finsupp.ext
    rintro ⟨x, y⟩
    simp [delta_apply, mul_assoc]
  rightMultiplicative a b t := by
    apply (pairCoords Γ).injective
    apply Finsupp.ext
    rintro ⟨x, y⟩
    simp [delta_apply, mul_assoc, mul_left_comm]
  leftNondegenerate := delta_span
  rightNondegenerate := delta_span
  T₁ := firstCanonical Γ
  T₂ := secondCanonical Γ
  T₃ := firstCanonical Γ
  T₄ := secondCanonical Γ
  cover₁ a b c := by
    apply (pairCoords Γ).injective
    apply Finsupp.ext
    rintro ⟨x, y⟩
    simp [delta_apply, pairCoords_mulFirst, firstCanonical_apply,
      pairCoords_tmul, mul_left_comm]
  cover₂ a b c := by
    apply (pairCoords Γ).injective
    apply Finsupp.ext
    rintro ⟨x, y⟩
    simp [delta_apply, pairCoords_mulSecond, secondCanonical_apply, pairCoords_tmul,
      mul_comm, mul_left_comm]
  cover₃ a b c := by
    apply (pairCoords Γ).injective
    apply Finsupp.ext
    rintro ⟨x, y⟩
    simp [delta_apply, pairCoords_mulFirst, firstCanonical_apply, pairCoords_tmul, mul_left_comm]
  cover₄ a b c := by
    apply (pairCoords Γ).injective
    apply Finsupp.ext
    rintro ⟨x, y⟩
    simp [delta_apply, pairCoords_mulSecond, secondCanonical_apply,
      pairCoords_tmul, mul_comm, mul_left_comm]
  coassociative := covered_coassociative
  leftIntegral := integral Γ
  rightIntegral := integral Γ
  leftIntegral_ne := integral_ne
  rightIntegral_ne := integral_ne
  leftInvariant := leftInvariant
  rightInvariant := rightInvariant

/-- A nonzero coproduct on an infinite discrete group cannot be an algebraic tensor.
A nonzero value at `z` gives a nonzero coordinate at every pair `(x, z - x)`. -/
private theorem coproduct_not_in_tensor {Γ : Type*} [AddCommGroup Γ] [Infinite Γ]
    (a : Functions Γ) (z : Γ) (ha : a z ≠ 0) (t : TensorSquare (Functions Γ)) :
    ¬ ∀ s, delta a s = tensorMul t s := by
  classical
  intro h
  obtain ⟨x, hx⟩ := ((pairCoords Γ t).support.image Prod.fst).exists_notMem
  let y := z - x
  let s := (Finsupp.single x 1 : Functions Γ) ⊗ₜ[ℂ] (Finsupp.single y 1 : Functions Γ)
  have hxy := congrArg (fun v : TensorSquare (Functions Γ) => pairCoords Γ v (x, y)) (h s)
  change pairCoords Γ (delta a s) (x, y) = pairCoords Γ (tensorMul t s) (x, y) at hxy
  have hz : x + y = z := by
    change x + (z - x) = z
    rw [add_comm]
    simp
  simp [delta_apply, pairCoords_tensorMul, pairCoords_tmul, s, hz] at hxy
  apply hx
  exact Finset.mem_image.mpr ⟨(x, y), Finsupp.mem_support_iff.mpr (hxy ▸ ha), rfl⟩

end
end OMA.S_mo_90583

open OMA.S_mo_90583

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90583.main) := by
  classical
  intro h
  let a : Functions (ULift ℤ) := Finsupp.single 0 1
  obtain ⟨C, ha, _, c, hc⟩ := h _ (functionQuantumGroup _) a
  obtain ⟨hl, _⟩ := hc ⟨a, ha⟩
  exact coproduct_not_in_tensor a 0 (by simp [a]) _ hl
