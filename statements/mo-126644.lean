import Mathlib

/-!
# Find a lower bound for a pre-invariant $Fol(L(F_m), X_m)$

Source: https://mathoverflow.net/questions/126644
Credit: @bufoproover

For each integer `m ≥ 2`, let `F_m` be the free group on the generators
`a_1, …, a_m`. On the complex Hilbert space `ℓ²(F_m)`, let `δ_g` be the
characteristic function of the singleton `{g}`. The unitary `U_{a_l}` sends
`δ_g` to `δ_{a_l g}`; equivalently, it sends `f` to the function
`g ↦ f(a_l⁻¹ g)`. The set `X_m` consists of these `m` generator unitaries.

For a real number `ε > 0`, the condition `Q(X_m, ε)` asks for a nonzero
finite-rank orthogonal projection `e` on `ℓ²(F_m)`. Write `k ≥ 1` for its
rank and choose an orthonormal basis `v_1, …, v_k` of its range. Let
`T^l_{i,j}` be the row `i`, column `j` entry of the compression of
`U_{a_l}` to that range, namely `⟪v_i, U_{a_l} v_j⟫` with the inner product
conjugate-linear in its first argument. For every `l = 1, …, m`, the same
projection must satisfy
`∑_{i,j=1}^k |T^l_{i,j}|² ≥ k(1 - ε²/2)` and
`|∑_{i=1}^k T^l_{i,i}| ≤ kε`. Here absolute values of complex numbers are
their moduli. The pre-invariant `Fol(L(F_m), X_m)` is the real infimum of
the positive `ε` satisfying this condition.

The problem asks for a lower bound for this pre-invariant. The explicit
bound stated here is `√(2(1 - √(2m - 1)/m))` for every `m ≥ 2`; it is not
asserted to be optimal. In Lean, `Fin m` and `Fin k` index the generators
and basis vectors, respectively, with index `r` representing index `r + 1`
in the source. The projection is represented by an arbitrary orthonormal
family of size `k`, namely the basis of its range.
-/

namespace OMA.S_mo_126644

open scoped BigOperators

abbrev Hilbert (m : ℕ) : Type :=
  lp (fun _ : FreeGroup (Fin m) => ℂ) 2

noncomputable def compressionEntry {m k : ℕ} (v : Fin k → Hilbert m)
    (l : Fin m) (i j : Fin k) : ℂ :=
  tsum (fun g : FreeGroup (Fin m) =>
    star (v i g) * v j ((FreeGroup.of l)⁻¹ * g))

def Q (m : ℕ) (ε : ℝ) : Prop :=
  ∃ (k : ℕ) (v : Fin k → Hilbert m),
    0 < k ∧ Orthonormal ℂ v ∧
      ∀ l : Fin m,
        (k : ℝ) * (1 - ε ^ 2 / 2) ≤
          (∑ i : Fin k, ∑ j : Fin k, ‖compressionEntry v l i j‖ ^ 2) ∧
        ‖∑ i : Fin k, compressionEntry v l i i‖ ≤ (k : ℝ) * ε

noncomputable def fol (m : ℕ) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ Q m ε}

theorem main : ∀ m : ℕ, 2 ≤ m →
    Real.sqrt (2 * (1 - Real.sqrt (2 * (m : ℝ) - 1) / (m : ℝ))) ≤ fol m := by
  sorry

end OMA.S_mo_126644
