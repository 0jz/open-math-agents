import Mathlib

/-!
# Example for a dynamical system which is not point-distal

Source: https://mathoverflow.net/questions/161249
Credit: @bufoproover

Does there exist a minimal topological dynamical system with transformation group
`ℤ` that is not point-distal and is not a horocycle example?

The phase space is a nonempty compact metric space `X`. A homeomorphism `f`
represents the action of `1 : ℤ`. Orbits use all integer iterates of `f`,
including the identity at zero and iterates of the inverse at negative
integers. Minimality means that every such orbit is dense in `X`.

Two points are proximal if the infimum of the distances between their
simultaneous integer iterates is zero, or equivalently if for every positive
real `ε` some integer iterate brings them within distance strictly less than
`ε`. A point is distal if it is proximal only to itself. A system is
point-distal if it has a distal point with dense orbit. In a minimal system,
failure of point-distality therefore means that every point has a distinct
proximal partner.

For a `ℤ`-action, the horocycle exclusion means that `f` must not be
topologically conjugate to a nonzero time map of a classical horocycle flow.
We use the left cosets `gΓ` in `PSL(2, ℝ) / Γ` with the quotient topology, where
`Γ` is discrete and the quotient is compact. At time `t` the map sends `gΓ` to
`u(t)gΓ`, with `u(t)` the projective class of the matrix with rows `(1, t)` and
`(0, 1)`.
-/

namespace OMA.S_mo_161249

open Matrix

abbrev PSL2 := Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

noncomputable def horocycleElement (t : ℝ) : PSL2 :=
  QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    ⟨!![1, t; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

def IsHorocycleTimeMap {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) : Prop :=
  ∃ (Γ : Subgroup PSL2) (_ : DiscreteTopology ↥Γ)
    (_ : CompactSpace (PSL2 ⧸ Γ)) (t : ℝ) (_ : t ≠ 0)
    (h : (PSL2 ⧸ Γ) ≃ₜ X),
    ∀ g : PSL2, f (h (QuotientGroup.mk g)) =
      h (QuotientGroup.mk (horocycleElement t * g))

theorem main :
    ∃ (X : Type) (m : MetricSpace X),
      letI : MetricSpace X := m
      Nonempty X ∧ CompactSpace X ∧
        ∃ f : X ≃ₜ X,
          let F : ℤ → Equiv.Perm X := fun n => (f.toEquiv : Equiv.Perm X) ^ n
          (∀ x : X, DenseRange (fun n : ℤ => F n x)) ∧
          (∀ x : X, ∃ y : X, y ≠ x ∧
            ∀ ε : ℝ, 0 < ε → ∃ n : ℤ, dist (F n x) (F n y) < ε) ∧
          ¬ IsHorocycleTimeMap f := by
  sorry

end OMA.S_mo_161249
