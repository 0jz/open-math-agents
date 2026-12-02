import Mathlib

/-!
# Almost acyclicity of the complex of noncollinear tuples in a finite projective plane

Source: https://mathoverflow.net/questions/422219

Let `F` be a finite field with many elements (say more than `7`) and `X = ℙ²(F)`. A set of
points of `X` is
noncollinear if any three of them are noncollinear. Let `C_n` be the free abelian group generated
by the noncollinear tuples `(x_0, …, x_n) ∈ X^(n+1)`, with differential
`d(x_0, …, x_n) = ∑ (-1)^i (x_0, …, x̂_i, …, x_n)` and augmentation `ε : C_0 → ℤ`.

**Question.** Is this augmented chain complex almost acyclic, i.e. is its homology zero except
for one term, the last nonzero term? (For `q = |F|` odd the longest arcs are conics with `q + 1`
points, and for `q` even they are hyperovals with `q + 2` points, which fixes the top degree.)

The analogous complex over an infinite field is acyclic by a cone argument (Suslin), and the
analogue one dimension lower is the complex of injective words. `main` states yes for every
finite field with sufficiently many elements: there is `q₀` such that for every finite field `F`
with at least `q₀` elements the augmented complex is exact at `C_0` and at every `C_(n+1)` for
which `C_(n+2)` is nonzero, i.e. at every degree below the top one. Exactness at `ℤ` holds
trivially.

Formalization. `ℙ²(F)` is `Projectivization F (Fin 3 → F)`, and three points are noncollinear
when they are projectively independent (representatives linearly independent). A tuple is
noncollinear when its entries are pairwise distinct and any three entries with distinct indices
are noncollinear. Chains in degree `n` are finitely supported integer combinations of
`(n + 1)`-tuples, and `C_n` is the span of the noncollinear ones; the differential and the
augmentation are defined on all tuples, and faces of noncollinear tuples are noncollinear, so
they restrict to the complex `C_*`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_422219

abbrev Pt (F : Type) [Field F] : Type := Projectivization F (Fin 3 → F)

def Noncollinear {F : Type} [Field F] {k : ℕ} (x : Fin k → Pt F) : Prop :=
  Function.Injective x ∧
    ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l → Projectivization.Independent ![x i, x j, x l]

noncomputable def chains (F : Type) [Field F] (n : ℕ) : Submodule ℤ ((Fin (n + 1) → Pt F) →₀ ℤ) :=
  Submodule.span ℤ {c | ∃ x : Fin (n + 1) → Pt F, Noncollinear x ∧ c = Finsupp.single x 1}

noncomputable def bd (F : Type) [Field F] (n : ℕ) :
    ((Fin (n + 2) → Pt F) →₀ ℤ) →ₗ[ℤ] ((Fin (n + 1) → Pt F) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x : Fin (n + 2) → Pt F =>
    ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (x ∘ i.succAbove) (1 : ℤ)

noncomputable def aug (F : Type) [Field F] : ((Fin 1 → Pt F) →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ => (1 : ℤ)

theorem main : ∃ q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F], q₀ ≤ Fintype.card F →
    (∀ c ∈ chains F 0, aug F c = 0 → ∃ w ∈ chains F 1, bd F 0 w = c) ∧
    ∀ n : ℕ, (∃ y : Fin (n + 3) → Pt F, Noncollinear y) →
      ∀ c ∈ chains F (n + 1), bd F n c = 0 →
        ∃ w ∈ chains F (n + 2), bd F (n + 1) w = c := by
  sorry

end OMA.S_mo_422219
