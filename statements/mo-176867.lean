import Mathlib

/-!
# Tensor product of commutators vs. commutator in a tensor product

Source: https://mathoverflow.net/questions/176867
Credit: @bufoproover

Let R be a commutative ring, with the parenthetical Noetherian hypothesis
treated as optional. Let V and W be finitely generated free R-modules and
let X and Y be finite subsets of End_R(V) and End_R(W), respectively.
Rank-zero modules and empty subsets are allowed. In Lean, R, V and W
are taken in the same universe.

All tensor products are over R. Let X ⊠ Y be the subset of End_R(V ⊗ W)
consisting of the endomorphisms x ⊗ 1 for x in X and 1 ⊗ y for y in Y,
where 1 denotes the identity on the other factor. The centralizer C_S
of each of these subsets S is the subalgebra of endomorphisms commuting
with every element of S.

Under which condition on R is the canonical algebra morphism
C_X ⊗ C_Y → C_(X ⊠ Y) an isomorphism for every such V, W, X and Y?
The morphism sends f ⊗ g to the endomorphism taking v ⊗ w to
f(v) ⊗ g(w). The isomorphism in the statement must agree with this
prescription on all pure tensors, which determines the morphism uniquely.
The source gives Dedekind domains as an example, since in that case
C_X is an R-module direct summand of End_R(V).

The criterion is weak global dimension at most two, expressed here by
flatness of the kernel of every linear map between finite free modules.
The coordinate modules are indexed by Fin m and Fin n for arbitrary
natural numbers m and n, including zero. For Noetherian R this criterion
is equivalent to regularity and Krull dimension at most two.
-/

namespace OMA.S_mo_176867

open scoped TensorProduct

def box {R : Type*} {V : Type*} {W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (X : Set (Module.End R V)) (Y : Set (Module.End R W)) :
    Set (Module.End R (V ⊗[R] W)) :=
  Set.image (Module.End.rTensorAlgHom R V W) X ∪
    Set.image (Module.End.lTensorAlgHom R W V) Y

def hasTensorCentralizerIso.{u} (R : Type u) [CommRing R] : Prop :=
  ∀ (V W : Type u)
    [AddCommGroup V] [Module R V] [Module.Finite R V] [Module.Free R V]
    [AddCommGroup W] [Module R W] [Module.Finite R W] [Module.Free R W]
    (X : Set (Module.End R V)) (Y : Set (Module.End R W)),
    X.Finite → Y.Finite →
      ∃ e : (Subalgebra.centralizer R X ⊗[R] Subalgebra.centralizer R Y) ≃ₐ[R]
          Subalgebra.centralizer R (box X Y),
        ∀ (f : Subalgebra.centralizer R X) (g : Subalgebra.centralizer R Y),
          (e (f ⊗ₜ[R] g) : Module.End R (V ⊗[R] W)) =
            TensorProduct.map (f : Module.End R V) (g : Module.End R W)

theorem main :
    ∀ (R : Type*) [CommRing R],
      hasTensorCentralizerIso R ↔
        ∀ (m n : ℕ) (A : (Fin m → R) →ₗ[R] (Fin n → R)),
          Module.Flat R ↥(LinearMap.ker A) := by
  sorry

end OMA.S_mo_176867
