import Mathlib

/-!
# Is $\mathcal{K}(H)$ injective $\mathcal{B}(H)$-module?

Source: https://mathoverflow.net/questions/194799
Credit: @bufoproover

Let H be a complex Hilbert space, with no restriction on dimension or
separability. Let B(H) be the algebra of bounded linear operators on H and
K(H) its subspace of compact operators, both with the operator norm. The
right action on K(H) is composition: T · a = T ∘ a.

Is K(H) injective as a right Banach B(H)-module? Interpreting injectivity in
the stated relative sense, the affirmative answer is: for any right Banach
B(H)-modules X and Y, any admissible bounded module morphism ξ : X → Y,
and any bounded module morphism φ : X → K(H), there exists a bounded module
morphism ψ : Y → K(H) with ψ ∘ ξ = φ.

A bounded module morphism is a bounded complex-linear map preserving the
right action. Admissibility means that ξ has a bounded complex-linear left
inverse, which need not preserve the action. The bounded associative
complex-bilinear actions on X and Y are represented by continuous algebra
homomorphisms from the opposite algebra into their bounded endomorphisms;
no separate unitality condition is imposed on these actions.
-/

namespace OMA.S_mo_194799

open Set

def compactOperators (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    Submodule ℂ (H →L[ℂ] H) where
  carrier := {T | IsCompactOperator T}
  zero_mem' := by
    change IsCompactOperator (fun _ : H => (0 : H))
    first
    | exact isCompactOperator_zero
    | exact ⟨{0}, isCompact_singleton, by simp⟩
  add_mem' := by
    intro S T hS hT
    change IsCompactOperator S at hS
    change IsCompactOperator T at hT
    change IsCompactOperator (S + T : H →L[ℂ] H)
    first
    | exact hS.add hT
    | obtain ⟨K, hK, hSK⟩ := hS
      obtain ⟨L, hL, hTL⟩ := hT
      refine ⟨(fun p : H × H => p.1 + p.2) '' (K ×ˢ L),
        (hK.prod hL).image (continuous_fst.add continuous_snd), ?_⟩
      filter_upwards [hSK, hTL] with x hx hy
      exact ⟨(S x, T x), ⟨hx, hy⟩, rfl⟩
  smul_mem' := by
    intro c T hT
    change IsCompactOperator T at hT
    change IsCompactOperator (c • T : H →L[ℂ] H)
    first
    | exact hT.smul c
    | obtain ⟨K, hK, hTK⟩ := hT
      refine ⟨(fun x : H => c • x) '' K,
        hK.image (continuous_const.smul continuous_id), ?_⟩
      filter_upwards [hTK] with x hx
      exact ⟨T x, hx, rfl⟩

def compactRight {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : ↥(compactOperators H)) (a : H →L[ℂ] H) : ↥(compactOperators H) :=
  ⟨T.val.comp a, by
    have hT : IsCompactOperator T.val := T.property
    exact hT.comp_clm a⟩

theorem main : ∀
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (ρX : (H →L[ℂ] H)ᵐᵒᵖ →ₙₐ[ℂ] (X →L[ℂ] X))
    (ρY : (H →L[ℂ] H)ᵐᵒᵖ →ₙₐ[ℂ] (Y →L[ℂ] Y)),
    Continuous (fun a => ρX a) →
    Continuous (fun a => ρY a) →
    ∀ (ξ : X →L[ℂ] Y),
      (∀ (a : H →L[ℂ] H) (x : X),
        ξ (ρX (MulOpposite.op a) x) = ρY (MulOpposite.op a) (ξ x)) →
      (∃ r : Y →L[ℂ] X, Function.LeftInverse r ξ) →
      ∀ (φ : X →L[ℂ] ↥(compactOperators H)),
        (∀ (a : H →L[ℂ] H) (x : X),
          φ (ρX (MulOpposite.op a) x) = compactRight (φ x) a) →
        ∃ ψ : Y →L[ℂ] ↥(compactOperators H),
          (∀ (a : H →L[ℂ] H) (y : Y),
            ψ (ρY (MulOpposite.op a) y) = compactRight (ψ y) a) ∧
          ψ.comp ξ = φ := by
  sorry

end OMA.S_mo_194799
