import Mathlib

/-!
# Dense ideals in C*-algebras and K-theory

Source: https://mathoverflow.net/questions/164934
Credit: @bufoproover

Let A be a nonunital complex C*-algebra and let I ⊆ A be a dense,
star-closed, two-sided complex ideal, with the norm inherited from A.
The ideal need not be norm closed. Does the inclusion carry all the
topological K-theory of A? The asserted answer is that the inclusion
induces isomorphisms on K₀ and K₁, as does the inclusion of the
unitization of I into the unitization of A.

The preliminary observation concerns approximating projections in Mₙ(A)
by projections in Mₙ(I). The question for the unitizations is how to
obtain a nearby projection in Mₙ(Ĩ) from a projection e = a + e₀ in
Mₙ(Ã), where e₀ is its scalar part. For each positive matrix size n and
each ε > 0, the asserted construction takes a self-adjoint perturbation
b = x + e₀ within ε of e, with x in Mₙ(I), and with 1/2 outside the
spectrum of b. Applying the spectral cutoff at 1/2 to b gives a projection
in Mₙ(Ĩ) within ε of e. The cutoff is zero below 1/2 and one above it;
its value at 1/2 is immaterial. A projection is a self-adjoint idempotent,
and distances are in the C*-matrix norm. Matrix indices are `Fin n`.

Both unitizations adjoin a complex scalar coordinate. In the unital
K-group presentations, generators are finite matrices of all sizes
(including size zero): idempotents for K₀ and invertibles for K₁.
Relations identify endpoints of norm-continuous paths in the corresponding
matrix space, make block sum addition, and set the zero idempotent or
identity invertible to zero, respectively. An invertible matrix over Ĩ
must have its inverse over Ĩ as well. The nonunital groups are the kernels
of the scalar quotient maps, presented by killing scalar classes since
the scalar quotient has a section. An isomorphism must send each class
to the class represented by the same matrices under inclusion.
-/

namespace OMA.S_mo_164934

abbrev UMatrix (A : Type*) (n : ℕ) :=
  CStarMatrix (Fin n) (Fin n) (Unitization ℂ A)

abbrev KFree (A : Type*) :=
  FreeAbelianGroup (Σ n : ℕ, UMatrix A n)

variable {A : Type*} [NonUnitalCStarAlgebra A]

def entriesIn (S : Set A) {n : ℕ} (p : UMatrix A n) : Prop :=
  ∀ i j, (p i j).snd ∈ S

def admissible (odd : Bool) (S : Set A) {n : ℕ} (p : UMatrix A n) : Prop :=
  entriesIn S p ∧
    if odd then
      ∃ q : UMatrix A n, entriesIn S q ∧ p * q = 1 ∧ q * p = 1
    else
      IsIdempotentElem p

noncomputable def blockSum {m n : ℕ} (p : UMatrix A m) (q : UMatrix A n) :
    UMatrix A (m + n) :=
  CStarMatrix.ofMatrix
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm p) 0 0
        (CStarMatrix.ofMatrix.symm q)))

def kSymbol {n : ℕ} (p : UMatrix A n) : KFree A :=
  FreeAbelianGroup.of ⟨n, p⟩

def kSupport (odd : Bool) (S : Set A) : AddSubgroup (KFree A) :=
  AddSubgroup.closure
    {z | ∃ (n : ℕ) (p : UMatrix A n), admissible odd S p ∧ z = kSymbol p}

noncomputable def kRelations (odd reduced : Bool) (S : Set A) :
    AddSubgroup (KFree A) :=
  AddSubgroup.closure
    {z |
      (∃ (n : ℕ) (p q : UMatrix A n) (γ : Path p q),
        (∀ t, admissible odd S (γ t)) ∧ z = kSymbol p - kSymbol q) ∨
      (∃ (m n : ℕ) (p : UMatrix A m) (q : UMatrix A n),
        admissible odd S p ∧ admissible odd S q ∧
          z = kSymbol (blockSum p q) - kSymbol p - kSymbol q) ∨
      (∃ n : ℕ, z = kSymbol (if odd then (1 : UMatrix A n) else 0)) ∨
      (reduced = true ∧ ∃ (n : ℕ) (p : UMatrix A n),
        admissible odd ({0} : Set A) p ∧ z = kSymbol p)}

noncomputable def kGroup (odd reduced : Bool) (S : Set A) :
    AddSubgroup (KFree A ⧸ kRelations odd reduced S) :=
  AddSubgroup.map (QuotientAddGroup.mk' (kRelations odd reduced S)) (kSupport odd S)

noncomputable def kClass (odd reduced : Bool) (S : Set A) (z : KFree A)
    (hz : z ∈ kSupport odd S) : ↥(kGroup odd reduced S) :=
  ⟨QuotientAddGroup.mk' (kRelations odd reduced S) z,
    AddSubgroup.mem_map.mpr ⟨z, hz, rfl⟩⟩

def inclusionIsIso (odd reduced : Bool) (S T : Set A) : Prop :=
  ∃ f : ↥(kGroup odd reduced S) ≃+ ↥(kGroup odd reduced T),
    ∀ (z : KFree A) (hz : z ∈ kSupport odd S),
      (f (kClass odd reduced S z hz)).val =
        QuotientAddGroup.mk' (kRelations odd reduced T) z

noncomputable def spectralCutoff {B : Type*} [CStarAlgebra B] (b : B) : B :=
  cfc (fun t : ℝ => if 1 / 2 < t then (1 : ℝ) else 0) b

theorem main :
    ∀ (A : Type*) [NonUnitalCStarAlgebra A],
      (¬ ∃ u : A, ∀ a : A, u * a = a ∧ a * u = a) →
      ∀ (I : TwoSidedIdeal A),
        Dense (I : Set A) →
        (∀ (c : ℂ) (a : A), a ∈ I → c • a ∈ I) →
        (∀ a : A, a ∈ I → star a ∈ I) →
        (∀ odd reduced : Bool, inclusionIsIso odd reduced (I : Set A) Set.univ) ∧
        (∀ (n : ℕ) (hn : 0 < n),
          letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
          ∀ e : UMatrix A n, IsStarProjection e →
            ∀ ε : ℝ, 0 < ε →
              ∃ b : UMatrix A n,
                IsSelfAdjoint b ∧ entriesIn (I : Set A) b ∧
                (∀ i j, (b i j).fst = (e i j).fst) ∧
                dist b e < ε ∧ (1 / 2 : ℝ) ∉ spectrum ℝ b ∧
                (let p := spectralCutoff b
                 IsStarProjection p ∧ entriesIn (I : Set A) p ∧ dist p e < ε)) := by
  sorry

end OMA.S_mo_164934
