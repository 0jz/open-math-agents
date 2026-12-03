import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Fundamental theorem of coalgebras

Source: https://mathoverflow.net/questions/90583

The finite-dimensional subcoalgebra analogue asks whether every element of an algebraic
quantum group over `ℂ` lies in a finite-dimensional coalgebra inside its underlying vector
space, with comultiplication inherited from the multiplier coproduct.

The coproduct is represented by its two actions on the tensor square. They are the two
maps in the double centralizer description of the multiplier algebra. The four covering
identities identify the canonical bijections with multiplication of the coproduct by an
element in one tensor leg. Coassociativity is the covered equation on the tensor cube.
The integrals are nonzero invariant linear functionals, with invariance expressed using
the canonical maps.

For the inclusion of a subcoalgebra, its algebraic comultiplication is mapped into the
ambient tensor square. Left and right multiplication by this tensor must give the two
actions of the ambient coproduct.
-/

namespace OMA.S_mo_90583

open scoped TensorProduct

universe u

abbrev TensorSquare (A : Type u) [AddCommMonoid A] [Module ℂ A] :=
  A ⊗[ℂ] A

section Algebra

variable {A : Type u} [NonUnitalRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- Multiplication of the nonunital tensor product algebra. -/
def tensorMul : TensorSquare A →ₗ[ℂ] TensorSquare A →ₗ[ℂ] TensorSquare A :=
  TensorProduct.map₂ (LinearMap.mul ℂ A) (LinearMap.mul ℂ A)

/-- Slice the second tensor leg by a functional. -/
def sliceRight (φ : A →ₗ[ℂ] ℂ) : TensorSquare A →ₗ[ℂ] A :=
  (TensorProduct.rid ℂ A).toLinearMap.comp (TensorProduct.map LinearMap.id φ)

/-- Slice the first tensor leg by a functional. -/
def sliceLeft (ψ : A →ₗ[ℂ] ℂ) : TensorSquare A →ₗ[ℂ] A :=
  (TensorProduct.lid ℂ A).toLinearMap.comp (TensorProduct.map ψ LinearMap.id)

/-- A regular multiplier Hopf algebra over `ℂ` with invariant integrals. -/
structure AlgebraicQuantumGroup (A : Type u) [NonUnitalRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] where
  nondegenerateLeft : ∀ a : A, (∀ b : A, a * b = 0) → a = 0
  nondegenerateRight : ∀ a : A, (∀ b : A, b * a = 0) → a = 0
  leftAction : A →ₗ[ℂ] TensorSquare A →ₗ[ℂ] TensorSquare A
  rightAction : A →ₗ[ℂ] TensorSquare A →ₗ[ℂ] TensorSquare A
  leftMultiplier : ∀ a x y, leftAction a (tensorMul x y) = tensorMul (leftAction a x) y
  rightMultiplier : ∀ a x y, rightAction a (tensorMul x y) = tensorMul x (rightAction a y)
  compatible : ∀ a x y, tensorMul x (leftAction a y) = tensorMul (rightAction a x) y
  leftMultiplicative : ∀ a b t, leftAction (a * b) t = leftAction a (leftAction b t)
  rightMultiplicative : ∀ a b t, rightAction (a * b) t = rightAction b (rightAction a t)
  leftNondegenerate :
    Submodule.span ℂ {z | ∃ a t, leftAction a t = z} = ⊤
  rightNondegenerate :
    Submodule.span ℂ {z | ∃ a t, rightAction a t = z} = ⊤
  T₁ : TensorSquare A ≃ₗ[ℂ] TensorSquare A
  T₂ : TensorSquare A ≃ₗ[ℂ] TensorSquare A
  T₃ : TensorSquare A ≃ₗ[ℂ] TensorSquare A
  T₄ : TensorSquare A ≃ₗ[ℂ] TensorSquare A
  cover₁ : ∀ a b x,
    leftAction a (x ⊗ₜ[ℂ] b) =
      TensorProduct.map ((LinearMap.mul ℂ A).flip x) LinearMap.id (T₁ (a ⊗ₜ[ℂ] b))
  cover₂ : ∀ a b y,
    rightAction b (a ⊗ₜ[ℂ] y) =
      TensorProduct.map LinearMap.id (LinearMap.mul ℂ A y) (T₂ (a ⊗ₜ[ℂ] b))
  cover₃ : ∀ a b x,
    rightAction a (x ⊗ₜ[ℂ] b) =
      TensorProduct.map (LinearMap.mul ℂ A x) LinearMap.id (T₃ (a ⊗ₜ[ℂ] b))
  cover₄ : ∀ a b y,
    leftAction b (a ⊗ₜ[ℂ] y) =
      TensorProduct.map LinearMap.id ((LinearMap.mul ℂ A).flip y) (T₄ (a ⊗ₜ[ℂ] b))
  coassociative : ∀ a b c : A,
    (TensorProduct.assoc ℂ A A A)
      (TensorProduct.map T₂.toLinearMap LinearMap.id
        ((TensorProduct.assoc ℂ A A A).symm (a ⊗ₜ[ℂ] T₁ (b ⊗ₜ[ℂ] c)))) =
    TensorProduct.map LinearMap.id T₁.toLinearMap
      ((TensorProduct.assoc ℂ A A A) (T₂ (a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c))
  leftIntegral : A →ₗ[ℂ] ℂ
  rightIntegral : A →ₗ[ℂ] ℂ
  leftIntegral_ne : leftIntegral ≠ 0
  rightIntegral_ne : rightIntegral ≠ 0
  leftInvariant : ∀ a b, sliceRight leftIntegral (T₂ (b ⊗ₜ[ℂ] a)) = leftIntegral a • b
  rightInvariant : ∀ a b, sliceLeft rightIntegral (T₁ (a ⊗ₜ[ℂ] b)) = rightIntegral a • b

/-- The coalgebra comultiplication agrees with the ambient multiplier coproduct. -/
def IsSubcoalgebra (Q : AlgebraicQuantumGroup A) (C : Submodule ℂ A) : Prop :=
  ∃ c : Coalgebra ℂ C,
    ∀ a : C, let Δa := TensorProduct.map C.subtype C.subtype (@CoalgebraStruct.comul ℂ C _ _ _ c.toCoalgebraStruct a)
      (∀ t, Q.leftAction a t = tensorMul Δa t) ∧
      (∀ t, Q.rightAction a t = tensorMul t Δa)

end Algebra

/-- Does the finite-dimensional subcoalgebra property hold for every algebraic quantum group? -/
theorem main :
    ∀ (A : Type u) [NonUnitalRing A] [Module ℂ A]
      [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
      (Q : AlgebraicQuantumGroup A) (a : A),
      ∃ C : Submodule ℂ A, a ∈ C ∧ FiniteDimensional ℂ C ∧ IsSubcoalgebra Q C := by sorry

end OMA.S_mo_90583
