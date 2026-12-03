import Mathlib

/-!
# MathOverflow 102180: the spinor construction of so(n,m) works in every signature

Source: https://mathoverflow.net/questions/102180
Credit: @mjkang-estrella

The question writes a basis `S^{μν}` of the Lie algebra of `SO(n,m)` through the relations
`[S^{μν}, S^{λρ}] = i (g^{μρ} S^{νλ} + g^{νλ} S^{μρ} - g^{μλ} S^{νρ} - g^{νρ} S^{μλ})`, where
`g = diag(-1, …, -1 (m times), 1, …, 1 (n times))`. It recalls that for `m = 1` any matrices `Γ^μ`
satisfying the Clifford relations give a representation through `S^{μν} = (i/4)[Γ^μ, Γ^ν]`, and its first
question asks whether this construction works for arbitrary `m` (especially `m = 0, 2`). The question
goes on to ask further, softer things (a global explanation, weights of spinor representations, and the
meaning of self-dual and anti-self-dual parts of tensors); this file states only the precise first
claim: for every `m` and `n`, every size `N` and every family of complex `N × N` matrices satisfying
the Clifford relations, the matrices `S^{μν}` satisfy the commutation relations above.

Encoding choices. Indices run over `Fin (m + n)`, the first `m` being the ones with `g = -1`.
The question writes the Clifford relation as `[Γ^μ, Γ^ν] = 2 g^{μν}`; with a commutator this is
impossible for `μ = ν`, so it is read, as is standard, as the anticommutator relation
`Γ^μ Γ^ν + Γ^ν Γ^μ = 2 g^{μν} · 1`. The bracket in the conclusion is the matrix commutator.
Since `g` is diagonal with entries `±1`, raised and lowered indices agree.

Status on MathOverflow: answered (yes); an answer there shows that the construction is independent of
the signature.
-/

namespace OMA.S_mo_102180

/-- The metric `g = diag(-1, …, -1, 1, …, 1)` with `m` entries `-1` followed by `n` entries `1`. -/
def g (m n : ℕ) (μ ν : Fin (m + n)) : ℂ :=
  if μ = ν then (if (μ : ℕ) < m then -1 else 1) else 0

/-- `S^{μν} = (i/4) [Γ^μ, Γ^ν]`. -/
noncomputable def S {m n N : ℕ} (Γ : Fin (m + n) → Matrix (Fin N) (Fin N) ℂ) (μ ν : Fin (m + n)) :
    Matrix (Fin N) (Fin N) ℂ :=
  (Complex.I / 4) • (Γ μ * Γ ν - Γ ν * Γ μ)

theorem main : ∀ (m n N : ℕ) (Γ : Fin (m + n) → Matrix (Fin N) (Fin N) ℂ),
    (∀ μ ν, Γ μ * Γ ν + Γ ν * Γ μ = (2 * g m n μ ν) • (1 : Matrix (Fin N) (Fin N) ℂ)) →
    ∀ μ ν l r, S Γ μ ν * S Γ l r - S Γ l r * S Γ μ ν =
      Complex.I • (g m n μ r • S Γ ν l + g m n ν l • S Γ μ r
        - g m n μ l • S Γ ν r - g m n ν r • S Γ μ l) := by
  sorry

end OMA.S_mo_102180
