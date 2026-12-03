import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Isocrystal
import Mathlib.Topology.Instances.Matrix

/-!
# Relation between arithmetic Frobenius and Frobenius on an unramified representation

Source: https://mathoverflow.net/questions/143922

The proposition asks whether the displayed comparison with a positive power of
Frobenius extends to every complete mixed-characteristic discrete valuation
field with perfect residue field. For an unramified representation the data
in this comparison depend only on the residue field `k`. The unramified Galois
quotient is `Gal(k̄/k)`, the coefficient field is `W(k)[1/p]`, and the
completed unramified coefficient field is `W(k̄)[1/p]`. Every perfect
characteristic-`p` field occurs as the residue field of `W(k)[1/p]`.

Choosing a basis puts each finite-dimensional continuous representation in
matrix form. The module `D` is the subspace of fixed vectors for the diagonal
action on the scalar extension of that representation. Its Frobenius acts
on the Witt fraction field coefficients. The statement asks for an arithmetic
Frobenius acting by a positive `p`-power iterate on `k̄` and for the stated
identity after linear scalar extension and the canonical comparison `α`.
-/

namespace OMA.S_mo_143922

open scoped TensorProduct

noncomputable section

universe u v

abbrev WittField (p : ℕ) (k : Type u) [Fact p.Prime] [Field k] [CharP k p]
    [PerfectRing k p] :=
  FractionRing (WittVector p k)

variable {p : ℕ} [Fact p.Prime]
variable {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
variable {l : Type v} [Field l] [CharP l p] [PerfectRing l p]

/-- The map on Witt fraction fields induced by a map of residue fields. -/
def wittFieldMap (f : k →+* l) : WittField p k →+* WittField p l :=
  IsFractionRing.map (WittVector.map_injective (p := p) f f.injective)

variable (p k)

abbrev UnramifiedQuotient := Gal(AlgebraicClosure k/k)
abbrev CoefficientField := WittField p (AlgebraicClosure k)

instance : Algebra (WittField p k) (CoefficientField p k) :=
  (wittFieldMap (p := p) (algebraMap k (AlgebraicClosure k))).toAlgebra

/-- The usual embedding of the p-adic numbers in the completed coefficient field. -/
def padicEmbedding : ℚ_[p] →+* CoefficientField p k :=
  (wittFieldMap (p := p) (ZMod.castHom (dvd_refl p) (AlgebraicClosure k))).comp
    (IsFractionRing.ringEquivOfRingEquiv (WittVector.equiv p).symm).toRingHom

/-- The unramified Galois action on the completed coefficient field. -/
def galoisAction (g : UnramifiedQuotient k) :
    CoefficientField p k →ₐ[WittField p k] CoefficientField p k where
  toRingHom := wittFieldMap (p := p) g.toRingHom
  commutes' a := by
    let inclusion := wittFieldMap (p := p) (algebraMap k (AlgebraicClosure k))
    let lift := wittFieldMap (p := p) g.toRingHom
    change (lift.comp inclusion) a = inclusion a
    suffices lift.comp inclusion = inclusion by rw [this]
    apply IsLocalization.ringHom_ext (nonZeroDivisors (WittVector p k))
    apply RingHom.ext
    intro w
    simp only [RingHom.comp_apply, inclusion, lift, wittFieldMap, IsFractionRing.map,
      IsLocalization.map_eq]
    apply congrArg (algebraMap (WittVector p (AlgebraicClosure k)) (CoefficientField p k))
    ext n
    simp [WittVector.map_coeff]

variable {p k}

abbrev Representation (p : ℕ) (k : Type u) [Fact p.Prime] [Field k] (d : ℕ) :=
  UnramifiedQuotient k →* Matrix.GeneralLinearGroup (Fin d) ℚ_[p]

/-- The action on the scalar extension of the representation, in coordinates. -/
def representationAction {d : ℕ} (ρ : Representation p k d) (g : UnramifiedQuotient k)
    (x : Fin d → CoefficientField p k) : Fin d → CoefficientField p k :=
  (Matrix.GeneralLinearGroup.map (padicEmbedding p k) (ρ g)).val.mulVec x

/-- The fixed vectors for the diagonal action on the completed scalar extension. -/
def invariants {d : ℕ} (ρ : Representation p k d) :
    Submodule (WittField p k) (Fin d → CoefficientField p k) where
  carrier := {x | ∀ g, representationAction ρ g (fun i => galoisAction p k g (x i)) = x}
  zero_mem' := by
    intro g
    simp only [Pi.zero_apply, map_zero]
    exact Matrix.mulVec_zero _
  add_mem' {x y} hx hy := by
    intro g
    change (∀ g, representationAction ρ g (fun i => galoisAction p k g (x i)) = x) at hx
    change (∀ g, representationAction ρ g (fun i => galoisAction p k g (y i)) = y) at hy
    simp only [Pi.add_apply, map_add]
    rw [show (fun i => galoisAction p k g (x i) + galoisAction p k g (y i)) =
      (fun i => galoisAction p k g (x i)) + (fun i => galoisAction p k g (y i)) from rfl]
    simp only [representationAction, Matrix.mulVec_add] at hx hy ⊢
    rw [hx g, hy g]
  smul_mem' a x hx := by
    intro g
    change (∀ g, representationAction ρ g (fun i => galoisAction p k g (x i)) = x) at hx
    have h : (fun i => galoisAction p k g ((a • x) i)) =
        (algebraMap (WittField p k) (CoefficientField p k) a) •
          (fun i => galoisAction p k g (x i)) := by
      ext i
      simp [Algebra.smul_def]
    rw [h]
    simp only [representationAction, Matrix.mulVec_smul] at hx ⊢
    rw [hx g]
    ext i
    simp [Algebra.smul_def]

/-- The author's proposed comparison, for arbitrary perfect residue fields. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p],
      ∃ (r : ℕ) (_ : 0 < r) (frob : UnramifiedQuotient k),
        (∀ x : AlgebraicClosure k, frob x = x ^ (p ^ r)) ∧
        ∀ (d : ℕ) (ρ : Representation p k d), Continuous ρ →
          ∃ (α : CoefficientField p k ⊗[WittField p k] invariants ρ ≃ₗ[CoefficientField p k]
              (Fin d → CoefficientField p k))
            (φr : invariants ρ →ₗ[WittField p k] invariants ρ),
            (∀ a x, α (a ⊗ₜ[WittField p k] x) = a • (x : Fin d → CoefficientField p k)) ∧
            (∀ x i, (φr x : Fin d → CoefficientField p k) i =
              (WittVector.FractionRing.frobenius p (AlgebraicClosure k))^[r] (x.val i)) ∧
            (∀ x, α (φr.baseChange (CoefficientField p k) (α.symm x)) =
              representationAction ρ frob⁻¹ x) := by
  sorry

end

end OMA.S_mo_143922
