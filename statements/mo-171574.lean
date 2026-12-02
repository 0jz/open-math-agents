import Mathlib

/-!
# A factorization system on Ch(R)

Source: https://mathoverflow.net/questions/171574
Credit: @bufoproover

Let R be an associative unital ring, not necessarily commutative, and let Ch(R)
be the category of integer-indexed chain complexes of left R-modules with
differentials lowering degree. The question allows extra hypotheses on R or a
restriction to bounded complexes if needed; neither restriction is imposed here.

Write Z₀ X for the kernel of the differential X₀ ⟶ X₋₁, with its inclusion
into X₀. The class E consists of chain maps f : X ⟶ Y for which the square
with top edge Z₀ f, vertical edges the cycle inclusions, and bottom edge f₀
is a pushout of R-modules, and for which fₙ is an isomorphism for every n < 0.

The class M consists of chain maps g : A ⟶ B for which gₙ is an isomorphism
for every n > 0 and the square with top edge Z₀ g, left edge the inclusion
Z₀ A ⟶ A₀, and bottom edge the identity of A₀ is a pushout of R-modules.
The right edge Z₀ B ⟶ A₀ can complete this pushout square exactly when Z₀ g
is an isomorphism; it is then the inverse of Z₀ g followed by the inclusion
into A₀.

The question asks whether E and M form a factorization system on Ch(R).
The affirmative statement means that the two classes are invariant under
composition with isomorphisms, every chain map factors as a map in E followed
by a map in M, and every commutative square with left edge in E and right edge
in M has a unique diagonal chain map making both triangles commute.
-/

namespace OMA.S_mo_171574

open CategoryTheory

abbrev Ch.{u} (R : Type u) [Ring R] := ChainComplex (ModuleCat.{u} R) ℤ

variable (R : Type*) [Ring R]

def E : MorphismProperty (Ch R) :=
  fun {X Y} f =>
    IsPushout (HomologicalComplex.cyclesMap f 0) (X.iCycles 0)
        (Y.iCycles 0) (f.f 0) ∧
      ∀ n : ℤ, n < 0 → IsIso (f.f n)

def M : MorphismProperty (Ch R) :=
  fun {A B} g =>
    IsIso (HomologicalComplex.cyclesMap g 0) ∧
      ∀ n : ℤ, 0 < n → IsIso (g.f n)

theorem main :
    MorphismProperty.HasFactorization (E R) (M R) ∧
    (E R).RespectsIso ∧ (M R).RespectsIso ∧
    (∀ {X Y A B : Ch R} (e : X ⟶ Y) (m : A ⟶ B),
      E R e → M R m →
      ∀ (a : X ⟶ A) (b : Y ⟶ B), CommSq a e m b →
        ∃! d : Y ⟶ A, e ≫ d = a ∧ d ≫ m = b) := by
  sorry

end OMA.S_mo_171574
