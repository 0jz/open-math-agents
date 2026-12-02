import Mathlib

/-!
# Crossed modules quasi-isomorphic to a quasi-abelian crossed module

Source: https://mathoverflow.net/questions/106436
Credit: @bufoproover

A crossed module ∂ : F → G is quasi-abelian if the inclusion of its center
∂Z : ZF → ZG is a quasi-isomorphism. Here ZF consists of the elements of F
fixed by all of G, and ZG consists of the central elements of G that act
trivially on F. The action is written on the left, using the inverse of the
right action in the preceding question. A quasi-isomorphism is a morphism
inducing isomorphisms on π₁ = G / im ∂ and π₂ = ker ∂. A chain of
quasi-isomorphisms is a finite zigzag, possibly empty, with arrows in either
direction.

Question 1. Suppose ∂ can be connected by such a zigzag to a quasi-abelian
crossed module. Then π₁ is abelian. Is the induced action of π₁ on π₂ trivial,
and what else can be said about ∂? The characterization stated here is that
such a zigzag exists exactly when π₁ is abelian, its action on π₂ is trivial,
and the crossed-extension class in H³(π₁, π₂) vanishes. Triviality of the
induced action is tested on all representatives in G. Vanishing is expressed
by the existence of a set-theoretic section s of G → π₁ and lifts t(a,b) in F
with s(a)s(b) = ∂(t(a,b))s(ab), such that
ρ(s(a))(t(b,c)) t(a,bc) = t(a,b) t(ab,c) for all a,b,c in π₁.
No normalization of s or t is required.

Question 2. If two quasi-abelian crossed modules can be connected by such
a zigzag, are their centers isomorphic in the derived category of abelian
groups, that is, can they be connected by a chain of quasi-isomorphisms of
complexes of abelian groups? The affirmative statement uses ℤ-indexed
cochain complexes, with each center placed in degrees −1 and 0, and zero
in all other degrees. The intermediate complexes need not be two-term
complexes.

Both questions are motivated by cohomology with coefficients in crossed
modules.
-/

namespace OMA.S_mo_106436

open CategoryTheory

abbrev CrossedModule.{u} : Type (u + 1) :=
  Σ F : GrpCat.{u}, Σ G : GrpCat.{u},
    {p : (F →* G) × (G →* MulAut F) //
      (∀ (g : G) (x : F), p.1 (p.2 g x) = g * p.1 x * g⁻¹) ∧
      (∀ x y : F, p.2 (p.1 x) y = x * y * x⁻¹)}

abbrev CrossedModule.F.{u} (X : CrossedModule.{u}) : GrpCat.{u} := X.1

abbrev CrossedModule.G.{u} (X : CrossedModule.{u}) : GrpCat.{u} := X.2.1

abbrev CrossedModule.boundary (X : CrossedModule) : X.F →* X.G := X.2.2.1.1

abbrev CrossedModule.rho (X : CrossedModule) : X.G →* MulAut X.F := X.2.2.1.2

def CrossedModule.normalRange (X : CrossedModule) :
    {N : Subgroup X.G // N.Normal} :=
  ⟨X.boundary.range, {
    conj_mem := by
      intro n hn g
      change ∃ x : X.F, X.boundary x = n at hn
      obtain ⟨x, rfl⟩ := hn
      exact ⟨X.rho g x, X.2.2.2.1 g x⟩ }⟩

def CrossedModule.pi1.{u} (X : CrossedModule.{u}) : GrpCat.{u} :=
  letI := X.normalRange.2
  GrpCat.of (X.G ⧸ X.normalRange.1)

def CrossedModule.quotient (X : CrossedModule) : X.G →* X.pi1 := by
  letI := X.normalRange.2
  change X.G →* (X.G ⧸ X.normalRange.1)
  exact QuotientGroup.mk' X.normalRange.1

def mapPi1 (X Y : CrossedModule)
    (a : X.F →* Y.F) (b : X.G →* Y.G)
    (h : ∀ x : X.F, Y.boundary (a x) = b (X.boundary x)) : X.pi1 →* Y.pi1 := by
  letI := X.normalRange.2
  letI := Y.normalRange.2
  change (X.G ⧸ X.normalRange.1) →* (Y.G ⧸ Y.normalRange.1)
  refine QuotientGroup.map X.normalRange.1 Y.normalRange.1 b ?_
  intro n hn
  change ∃ x : X.F, X.boundary x = n at hn
  obtain ⟨x, rfl⟩ := hn
  change ∃ y : Y.F, Y.boundary y = b (X.boundary x)
  exact ⟨a x, h x⟩

def mapPi2 (X Y : CrossedModule)
    (a : X.F →* Y.F) (b : X.G →* Y.G)
    (h : ∀ x : X.F, Y.boundary (a x) = b (X.boundary x)) :
    X.boundary.ker →* Y.boundary.ker := by
  have ha (x : X.boundary.ker) : a (x : X.F) ∈ Y.boundary.ker := by
    change Y.boundary (a (x : X.F)) = 1
    have hx : X.boundary (x : X.F) = 1 := x.property
    rw [h, hx, map_one]
  exact (a.comp X.boundary.ker.subtype).codRestrict Y.boundary.ker ha

def IsQuasiIsomorphism (X Y : CrossedModule)
    (a : X.F →* Y.F) (b : X.G →* Y.G) : Prop :=
  ∃ h : ∀ x : X.F, Y.boundary (a x) = b (X.boundary x),
    (∀ (g : X.G) (x : X.F), a (X.rho g x) = Y.rho (b g) (a x)) ∧
    Function.Bijective (mapPi1 X Y a b h) ∧ Function.Bijective (mapPi2 X Y a b h)

def CrossedZigzag.{u} (X Y : CrossedModule.{u}) : Prop :=
  Relation.EqvGen
    (fun A B : CrossedModule.{u} =>
      ∃ (a : A.F →* B.F) (b : A.G →* B.G), IsQuasiIsomorphism A B a b) X Y

def CrossedModule.sourceCenter (X : CrossedModule) : Subgroup X.F :=
  letI : MulDistribMulAction X.G X.F := MulDistribMulAction.compHom X.F X.rho
  FixedPoints.subgroup X.G X.F

def CrossedModule.targetCenter (X : CrossedModule) : Subgroup X.G :=
  Subgroup.center X.G ⊓ X.rho.ker

def CrossedModule.sourceCenterToCenter (X : CrossedModule) :
    X.sourceCenter →* Subgroup.center X.F := by
  have h (x : X.sourceCenter) : (x : X.F) ∈ Subgroup.center X.F := by
    rw [← Subgroup.centralizer_univ, Subgroup.mem_centralizer_iff]
    intro y _
    have hx : ∀ g : X.G, X.rho g (x : X.F) = (x : X.F) := x.property
    have he : X.rho (X.boundary y) (x : X.F) = y * (x : X.F) * y⁻¹ :=
      X.2.2.2.2 y (x : X.F)
    rw [hx] at he
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using
      congrArg (fun z : X.F => z * y) he.symm
  exact X.sourceCenter.subtype.codRestrict (Subgroup.center X.F) h

abbrev CrossedModule.sourceCenterGroup (X : CrossedModule) :
    CommGroup (↥X.sourceCenter) :=
  { (inferInstance : Group (↥X.sourceCenter)) with
    mul_comm := by
      intro x y
      apply Subtype.ext
      change (x : X.F) * (y : X.F) = (y : X.F) * (x : X.F)
      have hx : (x : X.F) ∈ Subgroup.center X.F :=
        (X.sourceCenterToCenter x).property
      rw [← Subgroup.centralizer_univ, Subgroup.mem_centralizer_iff] at hx
      exact (hx (y : X.F) (Set.mem_univ _)).symm }

abbrev CrossedModule.targetCenterGroup (X : CrossedModule) :
    CommGroup (↥X.targetCenter) :=
  { (inferInstance : Group (↥X.targetCenter)) with
    mul_comm := by
      intro x y
      apply Subtype.ext
      change (x : X.G) * (y : X.G) = (y : X.G) * (x : X.G)
      have hx : (x : X.G) ∈ Subgroup.center X.G ∧ (x : X.G) ∈ X.rho.ker :=
        x.property
      have hc := hx.1
      rw [← Subgroup.centralizer_univ, Subgroup.mem_centralizer_iff] at hc
      exact (hc (y : X.G) (Set.mem_univ _)).symm }

def CrossedModule.centerBoundary (X : CrossedModule) :
    X.sourceCenter →* X.targetCenter := by
  have h (x : X.sourceCenter) : X.boundary (x : X.F) ∈ X.targetCenter := by
    change X.boundary (x : X.F) ∈ Subgroup.center X.G ∧
      X.rho (X.boundary (x : X.F)) = 1
    constructor
    · rw [← Subgroup.centralizer_univ, Subgroup.mem_centralizer_iff]
      intro g _
      have hx : ∀ a : X.G, X.rho a (x : X.F) = (x : X.F) := x.property
      have he : X.boundary (X.rho g (x : X.F)) =
          g * X.boundary (x : X.F) * g⁻¹ := X.2.2.2.1 g (x : X.F)
      rw [hx] at he
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using
        congrArg (fun z : X.G => z * g) he.symm
    · apply MulEquiv.ext
      intro y
      change X.rho (X.boundary (x : X.F)) y = y
      have hx : (x : X.F) ∈ Subgroup.center X.F :=
        (X.sourceCenterToCenter x).property
      rw [← Subgroup.centralizer_univ, Subgroup.mem_centralizer_iff] at hx
      have he : X.rho (X.boundary (x : X.F)) y = (x : X.F) * y * (x : X.F)⁻¹ :=
        X.2.2.2.2 (x : X.F) y
      rw [he, ← hx y (Set.mem_univ _), mul_inv_cancel_right]
  exact (X.boundary.comp X.sourceCenter.subtype).codRestrict X.targetCenter h

def CrossedModule.center.{u} (X : CrossedModule.{u}) : CrossedModule.{u} :=
  ⟨GrpCat.of (↥X.sourceCenter), GrpCat.of (↥X.targetCenter),
    ⟨(X.centerBoundary, 1), by
      letI := X.sourceCenterGroup
      letI := X.targetCenterGroup
      constructor
      · intro g x
        change X.centerBoundary x = g * X.centerBoundary x * g⁻¹
        rw [mul_comm g (X.centerBoundary x), mul_inv_cancel_right]
      · intro x y
        change y = x * y * x⁻¹
        rw [mul_comm x y, mul_inv_cancel_right]⟩⟩

def CrossedModule.IsQuasiAbelian (X : CrossedModule) : Prop :=
  IsQuasiIsomorphism X.center X X.sourceCenter.subtype X.targetCenter.subtype

def CrossedModule.HasZeroClass (X : CrossedModule) : Prop :=
  ∃ (s : X.pi1 → X.G) (t : X.pi1 → X.pi1 → X.F),
    (∀ a, X.quotient (s a) = a) ∧
    (∀ a b, s a * s b = X.boundary (t a b) * s (a * b)) ∧
    (∀ a b c, X.rho (s a) (t b c) * t a (b * c) = t a b * t (a * b) c)

noncomputable def CrossedModule.centerComplex.{u} (X : CrossedModule.{u}) :
    CochainComplex AddCommGrpCat.{u} ℤ := by
  letI := X.sourceCenterGroup
  letI := X.targetCenterGroup
  let d : AddCommGrpCat.of (Additive (↥X.sourceCenter)) ⟶
      AddCommGrpCat.of (Additive (↥X.targetCenter)) :=
    AddCommGrpCat.ofHom (MonoidHom.toAdditive X.centerBoundary)
  have h : (ComplexShape.up ℤ).Rel (-1) 0 := by norm_num [ComplexShape.up]
  exact HomologicalComplex.double d h

def ComplexZigzag.{u} (A B : CochainComplex AddCommGrpCat.{u} ℤ) : Prop :=
  Relation.EqvGen
    (fun K L : CochainComplex AddCommGrpCat.{u} ℤ =>
      ∃ f : K ⟶ L, HomologicalComplex.quasiIso AddCommGrpCat (ComplexShape.up ℤ) f) A B

theorem main :
    (∀ X : CrossedModule,
      (∃ Y : CrossedModule, Y.IsQuasiAbelian ∧ CrossedZigzag X Y) ↔
        (∀ a b : X.pi1, a * b = b * a) ∧
        (∀ (g : X.G) (x : X.boundary.ker), X.rho g (x : X.F) = (x : X.F)) ∧
        X.HasZeroClass) ∧
    (∀ X Y : CrossedModule,
      X.IsQuasiAbelian → Y.IsQuasiAbelian → CrossedZigzag X Y →
        ComplexZigzag X.centerComplex Y.centerComplex) := by
  sorry

end OMA.S_mo_106436
