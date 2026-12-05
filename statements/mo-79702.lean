import Mathlib

/-!
# Unitary unit conjecture for group rings

Source: https://mathoverflow.net/questions/79702
Credit: @bufoproover

Let `K` be any field and `G` any torsion-free group. Here torsion-free
means that if `g ^ n = 1` for a positive natural number `n`, then `g = 1`.

For any group homomorphism `w` from `G` to the two-element sign group
`ℤ/2ℤ = {±1}`, define an involution on `K[G]` by extending
`g ↦ w(g) g⁻¹` by `K`-linearity. The residue classes `0` and `1` act
as the scalars `1` and `-1`, respectively, so both act as `1` in
characteristic two.

The question is whether every element `x` whose image under this
involution, multiplied on the right by `x`, equals `1` is trivial.
Here trivial means that `x = c g` for some `g ∈ G` and nonzero `c ∈ K`.
-/

namespace OMA.S_mo_79702

noncomputable def signedInversion {K : Type*} {G : Type*} [Field K] [Group G]
    (w : G →* Multiplicative (ZMod 2)) :
    MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G :=
  (Finsupp.linearCombination K (fun g : G =>
    MonoidAlgebra.single g⁻¹ ((-1 : K) ^ ZMod.val (Multiplicative.toAdd (w g))))).comp
      (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem main :
    ∀ (K : Type*) (G : Type*) [Field K] [Group G],
      (∀ g : G, IsOfFinOrder g → g = 1) →
      ∀ (w : G →* Multiplicative (ZMod 2)) (x : MonoidAlgebra K G),
        signedInversion w x * x = 1 →
        ∃ (g : G) (c : K), c ≠ 0 ∧ x = MonoidAlgebra.single g c := by
  sorry

end OMA.S_mo_79702
