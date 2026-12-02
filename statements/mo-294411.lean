import Mathlib

/-!
# Periodicity of the density of laminated lattices

Source: https://mathoverflow.net/questions/294411

Let `X_d` be the set of `d`-dimensional Euclidean lattices in which any two distinct points are at
distance at least `2`. The laminated lattices of Conway and Sloane are defined by: `𝓛_0` consists
of the one-point lattice, and `𝓛_{n+1}` consists of the lattices of minimal determinant among the
lattices in `X_{n+1}` into which some lattice of `𝓛_n` embeds isometrically. Let `λ_n` be the
common determinant of the lattices in `𝓛_n`. Conway and Sloane proved `λ_{24+n} = 2^{-n} λ_n` for
`0 ≤ n ≤ 24` (Sphere Packings, Lattices and Groups, Chapter 6; Conway-Sloane, Laminated lattices,
Ann. of Math. 116 (1982)).

**Question.** Does `λ_{24+n} = 2^{-n} λ_n` hold for every `n ∈ ℕ`?

`main` states yes: for every `n` the set `𝓛_{n+24}` is nonempty and every lattice in it has
determinant `2^{-n}` times the determinant of any lattice in `𝓛_n`.

Formalization. A lattice in `ℝ^n` is given by a basis `b` of `EuclideanSpace ℝ (Fin n)`; the
lattice is the `ℤ`-span of `b` and its determinant is the determinant of the Gram matrix
`(⟪b i, b j⟫)`, which does not depend on the chosen `ℤ`-basis. The condition of `X_n` says that
every nonzero lattice vector has norm at least `2`. A lattice spanned by `c` embeds isometrically
into the lattice spanned by `b` when some linear isometry `φ` maps every `c i` into the lattice of
`b`. `Laminated n` is the set of bases of the lattices of `𝓛_n`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_294411

abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

def lattice {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n)) : Submodule ℤ (E n) :=
  Submodule.span ℤ (Set.range b)

noncomputable def gramDet {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n)) : ℝ :=
  (Matrix.of fun i j => inner ℝ (b i) (b j)).det

def IsPacking {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n)) : Prop :=
  ∀ v ∈ lattice b, v ≠ 0 → 2 ≤ ‖v‖

def Laminated : (n : ℕ) → Set (Module.Basis (Fin n) ℝ (E n))
  | 0 => Set.univ
  | n + 1 =>
    let C : Set (Module.Basis (Fin (n + 1)) ℝ (E (n + 1))) :=
      {b | IsPacking b ∧ ∃ c ∈ Laminated n, ∃ φ : E n →ₗᵢ[ℝ] E (n + 1),
        ∀ i, φ (c i) ∈ lattice b}
    {b | b ∈ C ∧ ∀ b' ∈ C, gramDet b ≤ gramDet b'}

theorem main : ∀ n : ℕ, (Laminated (n + 24)).Nonempty ∧
    ∀ b ∈ Laminated (n + 24), ∀ c ∈ Laminated n,
      gramDet b = (2 : ℝ) ^ (-(n : ℤ)) * gramDet c := by
  sorry

end OMA.S_mo_294411
