import Mathlib

/-!
# Volume of bounded regions in hyperplane arrangements

Source: https://mathoverflow.net/questions/194272
Credit: @bufoproover

Start with a finite affine hyperplane arrangement H₀ in ℝⁿ and an arbitrary
function φ : ℝⁿ → ℚ. A primitive vector is an integer vector whose coordinate
absolute values have gcd 1. Enumerate all primitive vectors without repetition
as v₁, v₂, …, counting v and −v separately. The Lean enumeration starts at
index 0, so its entry at index k is vₖ₊₁. The infinite enumeration is part of
the data and does not exist in dimensions 0 and 1.

At stage i, adjoin to H₀ the hyperplanes for the first i vectors. The plane for
v has equation ⟨v, x⟩ = −φ(v), with integer coordinates and rational values
cast to ℝ. Each initial plane is represented by an equation ⟨a, x⟩ = b with
a nonzero. Coincident planes do not change the complement. A region is a
connected component of the complement, and each bounded region contributes
its Lebesgue volume once.

The question asks for a convergence criterion for these sums as i tends to
infinity. The criterion stated here is that the sums have a finite limit if
and only if the following set has finite Lebesgue measure: the points x off
all the initial and added planes such that, for every nonzero direction d,
some plane in that full family has (⟨a, x⟩ − b)⟨a, d⟩ < 0. This inequality
means that the ray from x in direction d crosses that plane.
-/

namespace OMA.S_mo_194272

open MeasureTheory
open scoped BigOperators ENNReal Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Primitive (n : ℕ) :=
  {v : Fin n → ℤ // Finset.univ.gcd (fun j : Fin n => (v j).natAbs) = 1}

noncomputable def realVector {n : ℕ} (v : Primitive n) : Space n :=
  WithLp.toLp 2 (fun j : Fin n => (v.val j : ℝ))

noncomputable def addedPlane {n : ℕ} (φ : Space n → ℚ) (v : Primitive n) :
    Space n × ℝ :=
  (realVector v, -(φ (realVector v) : ℝ))

noncomputable def stage {n : ℕ} (H₀ : Finset (Space n × ℝ))
    (φ : Space n → ℚ) (e : ℕ ≃ Primitive n) (i : ℕ) : Set (Space n × ℝ) :=
  (H₀ : Set (Space n × ℝ)) ∪
    Set.range (fun k : Fin i => addedPlane φ (e k.val))

noncomputable def signedValue {n : ℕ} (h : Space n × ℝ) (x : Space n) : ℝ :=
  inner ℝ h.1 x - h.2

def offPlanes {n : ℕ} (H : Set (Space n × ℝ)) : Set (Space n) :=
  {x | ∀ h ∈ H, signedValue h x ≠ 0}

noncomputable def boundedVolumeSum {n : ℕ} (H : Set (Space n × ℝ)) : ℝ≥0∞ :=
  ∑' C : {s : Set (Space n) // Bornology.IsBounded s ∧
      ∃ x ∈ offPlanes H, s = connectedComponentIn (offPlanes H) x},
    volume C.val

def criterionSet {n : ℕ} (H : Set (Space n × ℝ)) : Set (Space n) :=
  {x | x ∈ offPlanes H ∧
    ∀ d : Space n, d ≠ 0 → ∃ h ∈ H, signedValue h x * inner ℝ h.1 d < 0}

theorem main :
    ∀ (n : ℕ) (H₀ : Finset (Space n × ℝ))
      (h₀ : ∀ h ∈ H₀, h.1 ≠ 0) (φ : Space n → ℚ) (e : ℕ ≃ Primitive n),
      (∃ L : ℝ≥0∞, L < ⊤ ∧
        Filter.Tendsto (fun i => boundedVolumeSum (stage H₀ φ e i))
          Filter.atTop (𝓝 L)) ↔
        volume (criterionSet ((H₀ : Set (Space n × ℝ)) ∪ Set.range (addedPlane φ))) < ⊤ := by
  sorry

end OMA.S_mo_194272
