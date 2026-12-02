import Mathlib

/-!
# Ample completions of OMs and CUOMs

Source: https://arxiv.org/abs/2007.12527
Credit: @bufoproover

Conjecture 1: The tope graph of any COM of VC-dimension d has an ample
completion of VC-dimension d.

The ground set E is any finite coordinate set, possibly empty. A COM is a
nonempty set L of covectors with signs negative, zero, and positive. The
composition of X and Y keeps the nonzero entries of X and fills its zero
entries from Y. Face symmetry requires the composition of X with -Y to
belong to L for every X and Y in L. The separator of X and Y consists of
the coordinates where they have opposite nonzero signs. Strong elimination
requires, for each coordinate in the separator, a covector that is zero
there and agrees with the composition of X and Y everywhere outside the
separator.

We use the simple coordinate representation of the tope graph: constant
coordinates are omitted and only one coordinate is kept from each class of
coordinates that agree up to a fixed sign on all covectors. In this
representation each coordinate takes all three signs, and no two distinct
coordinates agree everywhere or are opposite everywhere. The topes are
the covectors with no zero entries. A tope is identified with its set of
positive coordinates, and two vertices of the Boolean cube are adjacent
when they differ in exactly one coordinate.

A family shatters S if every subset of S is the intersection of S with
some member of the family. It strongly shatters S if all those subsets
occur with one fixed assignment outside S. The VC-dimension is the
largest cardinality of a shattered set. A completion is a family in the
same Boolean cube containing every tope, with no requirement that the
containment be strict. It is ample if every shattered set is strongly
shattered. Its induced graph is then an ample partial cube.
-/

namespace OMA.S_arxiv_2007_12527

variable {E : Type*}

def signCompose (X Y : E → SignType) : E → SignType :=
  fun e => if X e = 0 then Y e else X e

def separator (X Y : E → SignType) : Set E :=
  {e | X e ≠ 0 ∧ X e = -(Y e)}

def IsCOM (L : Set (E → SignType)) : Prop :=
  L.Nonempty ∧
  (∀ X ∈ L, ∀ Y ∈ L, signCompose X (-Y) ∈ L) ∧
  (∀ X ∈ L, ∀ Y ∈ L, ∀ e ∈ separator X Y,
    ∃ Z ∈ L, Z e = 0 ∧
      ∀ f ∉ separator X Y, Z f = signCompose X Y f)

def IsSimple (L : Set (E → SignType)) : Prop :=
  (∀ (e : E) (s : SignType), ∃ X ∈ L, X e = s) ∧
  (∀ e f : E, e ≠ f →
    (∃ X ∈ L, X e ≠ X f) ∧ (∃ Y ∈ L, Y e ≠ -(Y f)))

noncomputable def topes [Fintype E] [DecidableEq E]
    (L : Set (E → SignType)) : Finset (Finset E) := by
  classical
  exact (Finset.univ : Finset E).powerset.filter fun T =>
    (fun e : E => if e ∈ T then SignType.pos else SignType.neg) ∈ L

def StronglyShatters [DecidableEq E] (C : Finset (Finset E)) (S : Finset E) : Prop :=
  ∃ A : Finset E, Disjoint A S ∧
    ∀ B : Finset E, B ⊆ S → A ∪ B ∈ C

theorem main : ∀ [Fintype E] [DecidableEq E] (L : Set (E → SignType)),
    IsCOM L → IsSimple L → ∀ d : ℕ, (topes L).vcDim = d →
    ∃ C : Finset (Finset E), topes L ⊆ C ∧ C.vcDim = d ∧
      ∀ S : Finset E, C.Shatters S → StronglyShatters C S := by
  sorry

end OMA.S_arxiv_2007_12527
