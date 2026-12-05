import Mathlib

/-!
# explicit zero 2-cocycle

Source: https://mathoverflow.net/questions/204685
Credit: @bufoproover

Let `G` be any group, `k` any field, and `ρ` a linear representation of
`G` on an `n`-dimensional vector space over `k`. Take `n : ℕ` and index
the rows and columns of `M = Mₙ(k)` by `Fin n`. The adjoint representation
acts on `M` by conjugation: `g · X = ρ(g) X ρ(g)⁻¹`. On `M ⊗[ℤ] M` the
action is diagonal, and the tensor product is over the integers, not over
`k`.

Use inhomogeneous cochains. A representative `u : G → M` of a class in
`H¹(G, Ad ρ)` satisfies `u(στ) = u(σ) + σ · u(τ)` for all `σ, τ ∈ G`.
Its cup-square cochain is `C(σ, τ) = u(σ) ⊗ (σ · u(τ))`.

The source asks whether twice the cup square is the coboundary of an
explicit function `f : G → M ⊗[ℤ] M`. The single pure tensor in the source
display is the formula for `C`, so the intended doubled cup-square identity
is `2 • C(σ, τ) = σ · f(τ) - f(στ) + f(σ)`. A solution is one function
`f` satisfying this identity for every pair `σ, τ ∈ G`; the source gives
no separate criterion for explicitness.
-/

namespace OMA.S_mo_204685

noncomputable def adjoint {k : Type*} [Field k] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) k) :
    Matrix (Fin n) (Fin n) k →ₗ[ℤ] Matrix (Fin n) (Fin n) k :=
  (MulSemiringAction.toRingHom
    (ConjAct (Matrix.GeneralLinearGroup (Fin n) k))
    (Matrix (Fin n) (Fin n) k)
    (ConjAct.toConjAct A)).toAddMonoidHom.toIntLinearMap

theorem main :
    ∀ (G : Type*) [Group G] (k : Type*) [Field k] (n : ℕ)
      (ρ : G →* Matrix.GeneralLinearGroup (Fin n) k)
      (u : G → Matrix (Fin n) (Fin n) k),
      (∀ σ τ : G, u (σ * τ) = u σ + adjoint (ρ σ) (u τ)) →
        ∃ f : G → TensorProduct ℤ (Matrix (Fin n) (Fin n) k)
            (Matrix (Fin n) (Fin n) k),
          ∀ σ τ : G,
            let A := adjoint (ρ σ)
            (2 : ℤ) • TensorProduct.tmul ℤ (u σ) (A (u τ)) =
              TensorProduct.map A A (f τ) - f (σ * τ) + f σ := by
  sorry

end OMA.S_mo_204685
