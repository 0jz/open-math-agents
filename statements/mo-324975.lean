import Mathlib

/-!
# Schur function on unit circles

Source: https://mathoverflow.net/questions/324975
Credit: @bufoproover

Let T^d be the set of complex d-tuples t with |tᵢ| = 1 for every i. For any
partition λ of n, the source defines s_λ(x) as the quotient of the d-by-d
determinants with entries xᵢ^(d + λⱼ - j) and xᵢ^(d - j), respectively,
with i and j running from 1 through d. Find lower and upper bounds in u for
|s_λ(t)| when |tᵢ - tⱼ| < u for every pair i, j, and also when
|tᵢ - tⱼ| > u for some pair i, j.

Here d and n are natural numbers, u is real, and tuple coordinates are indexed
by Fin d. Both distance tests are strict and include diagonal pairs. A
partition of n is represented by a Young diagram with n cells, with rows
and columns numbered from zero. Missing parts of λ are zero. The displayed
determinant uses only the first d parts even if λ has more than d parts.
At coincident coordinates we use the polynomial extension of that quotient:
the sum over semistandard tableaux of the first d rows of the diagram, with
entries in Fin d and one coordinate factor per cell. The empty tableau
contributes 1.

The bounds must be uniform in t for fixed d and λ; the source does not require
sharpness. Writing D = |s_λ(1, …, 1)|, the statement gives the bounds
D · max(0, 1 - (n u)^2 / 2) and D in the first regime, with n the size of
the original partition. In the second regime, the modulus is 1 if the first
d parts, including any padded zeros, are all equal. Otherwise the bounds
are 0 and D - 2 + √(4 - max(0, u)^2). Clamping u to zero in this last bound
gives D for nonpositive u, and no separated pair is possible for u ≥ 2.
-/

namespace OMA.S_mo_324975

open scoped BigOperators

def firstRows (μ : YoungDiagram) (d : ℕ) : YoungDiagram where
  cells := μ.cells.filter (fun c => c.1 < d)
  isLowerSet := by
    intro b a hab hb
    change b ∈ μ.cells.filter (fun c => c.1 < d) at hb
    change a ∈ μ.cells.filter (fun c => c.1 < d)
    obtain ⟨hbμ, hbd⟩ := Finset.mem_filter.mp hb
    have haμ : a ∈ μ.cells := μ.isLowerSet hab hbμ
    exact Finset.mem_filter.mpr ⟨haμ, lt_of_le_of_lt hab.1 hbd⟩

abbrev BoundedTableau (ν : YoungDiagram) (d : ℕ) :=
  {T : SemistandardYoungTableau ν //
    ∀ c : ℕ × ℕ, c ∈ ν.cells → T c.1 c.2 < d}

noncomputable def schurEval {d : ℕ} (μ : YoungDiagram) (x : Fin d → ℂ) : ℂ := by
  classical
  let ν := firstRows μ d
  let encode (T : BoundedTableau ν d) (c : ↥ν.cells) : Fin d :=
    ⟨T.val c.val.1 c.val.2, T.property c.val c.property⟩
  letI : Fintype (BoundedTableau ν d) := Fintype.ofInjective encode (by
    intro S T h
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro i j
    by_cases hc : (i, j) ∈ ν.cells
    · exact congrArg (fun k : Fin d => k.val) (congrFun h ⟨(i, j), hc⟩)
    · have hm : (i, j) ∉ ν := fun hmem =>
        hc ((YoungDiagram.mem_cells (i, j)).2 hmem)
      exact (S.val.zeros' hm).trans (T.val.zeros' hm).symm)
  exact ∑ T : BoundedTableau ν d, ∏ c : ↥ν.cells, x (encode T c)

theorem main :
    ∀ (d n : ℕ) (μ : YoungDiagram), μ.cells.card = n →
      let D : ℝ := ‖schurEval μ (fun _ : Fin d => 1)‖
      ∀ (u : ℝ) (t : Fin d → ℂ), (∀ i, ‖t i‖ = 1) →
        ((∀ i j, ‖t i - t j‖ < u) →
          D * max 0 (1 - ((n : ℝ) * u) ^ 2 / 2) ≤ ‖schurEval μ t‖ ∧
            ‖schurEval μ t‖ ≤ D) ∧
        ((∃ i j, u < ‖t i - t j‖) →
          ((∀ i j : Fin d, μ.rowLen i.val = μ.rowLen j.val) →
            ‖schurEval μ t‖ = 1) ∧
          ((∃ i j : Fin d, μ.rowLen i.val ≠ μ.rowLen j.val) →
            0 ≤ ‖schurEval μ t‖ ∧
              ‖schurEval μ t‖ ≤ D - 2 + Real.sqrt (4 - (max 0 u) ^ 2))) := by
  sorry

end OMA.S_mo_324975
