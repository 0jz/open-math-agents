import Mathlib

/-!
# Is it possible to define Hopf algebra as an object in the category of (associative) algebras?

Source: https://mathoverflow.net/questions/140365
Credit: @bufoproover

Over a field `K`, a bialgebra is a comonoid in the category of unital associative
`K`-algebras, or equivalently a monoid in the category of coassociative counital
`K`-coalgebras. Can the antipode axioms likewise be replaced by equivalent
commutative diagrams in the category of associative `K`-algebras?

The affirmative formulation allows an auxiliary algebra. For any `K`-bialgebra
`A`, let `V = A ⊗[K] A` and let `F : V → V` be the `K`-linear fusion map
given on pure tensors by `F(a ⊗ b) = Δ(a) * (1 ⊗ b)`, using multiplication in
the tensor product algebra. Let `E` be the trivial square-zero extension
`K ⊕ V`, with the same scalar action on the left and on the right of `V`.
Then `A` admits a Hopf algebra structure extending its given bialgebra structure
if and only if there is a `K`-algebra automorphism of `E` whose underlying
algebra homomorphism fixes every `(r, 0)` and sends every `(0, x)` to `(0, F x)`.
The two inverse identities give the diagrams in associative algebras.
No finite-dimensionality, commutativity, or cocommutativity assumption is imposed.
-/

namespace OMA.S_mo_140365

noncomputable def fusion (K : Type*) (A : Type*) [Field K] [Ring A] [Bialgebra K A] :
    TensorProduct K A A →ₗ[K] TensorProduct K A A :=
  TensorProduct.lift
    ((LinearMap.mul K (TensorProduct K A A)).compl₁₂
      (Bialgebra.comulAlgHom K A).toLinearMap (TensorProduct.mk K A A 1))

def HasSquareZeroLift (K : Type*) (V : Type*) [Field K] [AddCommGroup V]
    [Module K V] (F : V →ₗ[K] V) : Prop :=
  letI : Module (MulOpposite K) V :=
    Module.compHom V (RingEquiv.toOpposite K).symm.toRingHom
  letI : IsCentralScalar K V := ⟨fun _ _ => rfl⟩
  ∃ e : TrivSqZeroExt K V ≃ₐ[K] TrivSqZeroExt K V,
    (∀ r : K, e.toAlgHom (TrivSqZeroExt.inl (M := V) r) =
      TrivSqZeroExt.inl (M := V) r) ∧
    (∀ x : V, e.toAlgHom (TrivSqZeroExt.inr (R := K) x) =
      TrivSqZeroExt.inr (R := K) (F x))

theorem main : ∀ (K : Type*) (A : Type*) [Field K] [Ring A] [b : Bialgebra K A],
    (∃ h : HopfAlgebra K A, h.toHopfAlgebraStruct.toBialgebra = b) ↔
      HasSquareZeroLift K (TensorProduct K A A) (fusion K A) := by
  sorry

end OMA.S_mo_140365
