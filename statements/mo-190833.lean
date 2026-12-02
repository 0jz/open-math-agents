import Mathlib

/-!
# Strange invocation of Shapiro's lemma

Source: https://mathoverflow.net/questions/190833
Credit: @bufoproover

Let G be a group, H a subgroup, and M and N arbitrary ℚ[G]-modules.
The question asks why Shapiro's lemma in degree-zero group homology gives
`((ℚ ⊗_H ℚ[G]) ⊗_ℚ M) ⊗_G N ≅ M ⊗_H N`.

Here ℚ has trivial H-action, and tensoring over a group means tensoring
over its rational group algebra. The modules M and N are given as left
representations. When a balanced tensor product needs a right action on
its first factor, the corresponding right action is `m · g = g⁻¹ m`.
The right permutation action on the cosets Hg in `ℚ ⊗_H ℚ[G]` becomes
the left permutation action on G ⧸ H via inversion, which sends Hg to g⁻¹H.

Ordinary tensor products over ℚ carry the diagonal action. The outer
balanced tensor on the left and the balanced tensor on the right are
expressed as coinvariants of the corresponding diagonal representations.
On the right, both representations are restricted to H. The claimed
isomorphism is a ℚ-linear equivalence.
-/

namespace OMA.S_mo_190833

theorem main : ∀ {G : Type*} [Group G] (H : Subgroup G)
    {M : Type*} {N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N]
    (ρM : Representation ℚ G M) (ρN : Representation ℚ G N),
    Nonempty
      (Representation.Coinvariants (k := ℚ) (G := G)
          (V := TensorProduct ℚ (TensorProduct ℚ (MonoidAlgebra ℚ (G ⧸ H)) M) N)
          (((Representation.ofMulAction ℚ G (G ⧸ H)).tprod ρM).tprod ρN) ≃ₗ[ℚ]
        Representation.Coinvariants (k := ℚ) (G := ↥H)
          (V := TensorProduct ℚ M N)
          (Representation.tprod (ρM.comp H.subtype) (ρN.comp H.subtype))) := by
  sorry

end OMA.S_mo_190833
