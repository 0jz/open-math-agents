import Mathlib

/-!
# Subspaces avoiding a Cartan subalgebra

Source: https://mathoverflow.net/questions/481910

Let `G` be a simple complex algebraic group acting on its Lie algebra `𝔤` by the adjoint
representation. The source asks for the value of
`max {d | every subspace U ≤ 𝔤 with dim U ≤ d meets some Cartan subalgebra 𝔱 in 0}`,
with particular interest in `𝔤 = 𝔰𝔩ₙ(ℂ)`. Since all Cartan subalgebras have dimension
`rank 𝔤`, a subspace of dimension `dim 𝔤 - rank 𝔤 + 1` meets every Cartan subalgebra, so this
maximum is at most the codimension `dim 𝔤 - rank 𝔤` of a Cartan subalgebra. The comments
conjecture that the maximum equals this codimension (`n² - n` for `𝔰𝔩ₙ`), which is verified
there only for `𝔰𝔩₂` and sketched for `𝔰𝔩₃`; the question is unanswered.

`main` states the conjectured value: for every finite-dimensional simple complex Lie algebra `L`
and every Cartan subalgebra `H₀` of `L`, the greatest `d` such that every subspace of dimension
at most `d` is disjoint from some Cartan subalgebra is `dim L - dim H₀`. A disproof is a simple
`L` with a subspace of dimension at most `dim L - dim H₀` meeting every Cartan subalgebra
nontrivially.

Formalization. Simple complex Lie algebras are exactly the Lie algebras of simple complex
algebraic groups. Cartan subalgebras are `LieSubalgebra.IsCartanSubalgebra` (nilpotent and
self-normalizing); over `ℂ` and for semisimple `L` these are the maximal toral subalgebras.
"Trivial intersection" is `Disjoint U H.toSubmodule`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_481910

def AvoidsCartan (L : Type) [LieRing L] [LieAlgebra ℂ L] (d : ℕ) : Prop :=
  ∀ U : Submodule ℂ L, Module.finrank ℂ U ≤ d →
    ∃ H : LieSubalgebra ℂ L, H.IsCartanSubalgebra ∧ Disjoint U H.toSubmodule

theorem main :
    ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L]
      (H₀ : LieSubalgebra ℂ L), H₀.IsCartanSubalgebra →
        IsGreatest {d : ℕ | AvoidsCartan L d} (Module.finrank ℂ L - Module.finrank ℂ H₀) := by
  sorry

end OMA.S_mo_481910
