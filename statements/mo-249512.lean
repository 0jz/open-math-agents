import Mathlib

/-!
# Purely inseparable $k$-rational dominant maps between an absolutely irreducible $k$-surface and $\mathbb{P}^2$

Source: https://mathoverflow.net/questions/249512
Credit: @bufoproover

Let k be an algebraically closed or finite field of prime characteristic p,
and let X be an absolutely irreducible surface over k. Are the following
conditions equivalent?

* There is a dominant rational map φ from X to ℙ² over k that is purely inseparable.
* There is a dominant rational map ψ from ℙ² to X over k that is purely inseparable,
  so that X is a generalized Zariski surface.

Must φ and ψ have equal degrees? The degree clause states the affirmative
for every pair of such maps, not just for a pair chosen to have equal degrees.

A surface is an integral variety of dimension two. Its function field K is
finitely generated as a field over k and has transcendence degree two.
Since the allowed base fields are perfect, absolute irreducibility is
expressed by requiring the tensor product of K with an algebraic closure of k
over k to be a domain. The function field of ℙ² is the fraction field of
the polynomial ring over k in two variables indexed by `Fin 2`, namely 0 and 1.

The maps need not be defined everywhere. Pullback represents each dominant
rational map by a k-algebra embedding from the target function field to the
source function field. Pure inseparability refers to the induced field
extension, and the degree is the dimension of the source function field
over the image of the embedding. These extensions are finite, and degree
one is allowed.
-/

namespace OMA.S_mo_249512

open scoped TensorProduct

abbrev PlaneFunctionField (k : Type*) [Field k] :=
  FractionRing (MvPolynomial (Fin 2) k)

noncomputable def extensionDegree {F E : Type*} [Field F] [Field E]
    (f : F →+* E) : ℕ :=
  letI : Algebra F E := f.toAlgebra
  Module.finrank F E

theorem main :
    ∀ (k : Type*) [Field k] (p : ℕ) [CharP k p],
      p.Prime → (IsAlgClosed k ∨ Finite k) →
      ∀ (K : Type*) [Field K] [Algebra k K],
        Algebra.EssFiniteType k K → Algebra.trdeg k K = 2 →
        IsDomain (AlgebraicClosure k ⊗[k] K) →
        ((∃ φ : PlaneFunctionField k →ₐ[k] K,
            RingHom.IsPurelyInseparable φ.toRingHom) ↔
          (∃ ψ : K →ₐ[k] PlaneFunctionField k,
            RingHom.IsPurelyInseparable ψ.toRingHom)) ∧
        (∀ (φ : PlaneFunctionField k →ₐ[k] K) (ψ : K →ₐ[k] PlaneFunctionField k),
          RingHom.IsPurelyInseparable φ.toRingHom →
          RingHom.IsPurelyInseparable ψ.toRingHom →
          extensionDegree φ.toRingHom = extensionDegree ψ.toRingHom) := by
  sorry

end OMA.S_mo_249512
