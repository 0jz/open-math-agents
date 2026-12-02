import Mathlib

/-!
# Connection between quasifibrations and homotopy cartesian squares

Source: https://mathoverflow.net/questions/194691
Credit: @bufoproover

A continuous map p : E → B is a quasifibration if, for every b in B, the
canonical inclusion of the strict fiber over b into the homotopy fiber over b
is a weak homotopy equivalence. Let I be the closed real interval [0, 1].
The homotopy fiber consists of pairs (e, γ) where γ is a path from p(e) to b.
The inclusion uses the constant path. A weak homotopy equivalence induces a
bijection on path components and an isomorphism on πₙ for every n ≥ 1 at
every base point of the domain.

Consider a commutative square of continuous maps i : Y → E, q : Y → X,
p : E → B, and f : X → B, with p ∘ i = f ∘ q. Replace p by its mapping
path fibration, whose points are pairs (e, γ) with γ(0) = p(e) and whose
projection is evaluation at 1. Pulling this fibration back along f gives
the space P of triples (x, e, γ) with γ(0) = p(e) and γ(1) = f(x).
The comparison c : Y → P sends y to (q(y), i(y), const(p(i(y)))).
The space of maps from I has the compact-open topology, and the fiber and
pullback models have their subspace topologies. The square is homotopy
cartesian if c is a weak homotopy equivalence. In particular, p is a
quasifibration exactly when the strict fiber square over the singleton
{b} is homotopy cartesian for every b in B.

Can homotopy cartesian squares be characterized by a map constructed from
the square being a quasifibration? The affirmative statement uses the
projection from the mapping cylinder of c to I. The cylinder is the
quotient of the disjoint union (Y × I) ⊔ P identifying (y, 1) with c(y).
The projection sends the class of (y, t) to t and the class of every
point of P to 1. For every commutative square as above, with no
nonemptiness or surjectivity assumptions, the square is homotopy
cartesian if and only if this projection is a quasifibration.
-/

namespace OMA.S_mo_194691

open scoped Topology Topology.Homotopy

variable {A B D E X Y : Type*}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
variable [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]

def mapPathComponents (g : C(A, D)) : ZerothHomotopy A → ZerothHomotopy D :=
  Quot.lift (r := @Joined A _) (fun a : A => Quot.mk (@Joined D _) (g a))
    (fun _ _ h => Quot.sound (Joined.map h g.continuous))

def mapGenLoop {N : Type*} (g : C(A, D)) (a : A)
    (γ : GenLoop N A a) : GenLoop N D (g a) :=
  ⟨g.comp γ.1, fun t ht => congrArg g (GenLoop.boundary γ t ht)⟩

def mapHomotopyGroup (g : C(A, D)) (a : A) (n : ℕ) :
    HomotopyGroup (Fin n) A a → HomotopyGroup (Fin n) D (g a) :=
  Quotient.map (mapGenLoop g a) fun γ δ (h : GenLoop.Homotopic γ δ) =>
    show GenLoop.Homotopic (mapGenLoop g a γ) (mapGenLoop g a δ) from
      Nonempty.elim h (fun H => ⟨H.compContinuousMap g⟩)

def IsWeakHomotopyEquivalence (g : C(A, D)) : Prop :=
  Function.Bijective (mapPathComponents g) ∧
    ∀ (a : A) (n : ℕ), 1 ≤ n → Function.Bijective (mapHomotopyGroup g a n)

abbrev StrictFiber (g : C(A, B)) (b : B) :=
  {a : A // g a = b}

abbrev HomotopyFiber (g : C(A, B)) (b : B) :=
  {z : A × C(↑unitInterval, B) // z.2 0 = g z.1 ∧ z.2 1 = b}

noncomputable def constantPath : C(B, C(↑unitInterval, B)) :=
  ContinuousMap.curry (⟨Prod.fst, continuous_fst⟩ : C(B × ↑unitInterval, B))

noncomputable def fiberComparison (g : C(A, B)) (b : B) :
    C(StrictFiber g b, HomotopyFiber g b) where
  toFun a := ⟨(a.1, constantPath (g a.1)), ⟨rfl, a.2⟩⟩
  continuous_toFun :=
    (continuous_subtype_val.prodMk
      (constantPath.continuous.comp (g.continuous.comp continuous_subtype_val))).subtype_mk
        (fun a : StrictFiber g b => And.intro rfl a.2)

def IsQuasifibration (g : C(A, B)) : Prop :=
  ∀ b : B, IsWeakHomotopyEquivalence (fiberComparison g b)

abbrev HomotopyPullback (p : C(E, B)) (f : C(X, B)) :=
  {z : (X × E) × C(↑unitInterval, B) //
    z.2 0 = p z.1.2 ∧ z.2 1 = f z.1.1}

noncomputable def squareComparison (i : C(Y, E)) (q : C(Y, X))
    (p : C(E, B)) (f : C(X, B)) (h : ∀ y : Y, p (i y) = f (q y)) :
    C(Y, HomotopyPullback p f) where
  toFun y := ⟨((q y, i y), constantPath (p (i y))), ⟨rfl, h y⟩⟩
  continuous_toFun :=
    ((q.continuous.prodMk i.continuous).prodMk
      (constantPath.continuous.comp (p.continuous.comp i.continuous))).subtype_mk
        (fun y => And.intro rfl (h y))

def cylinderRel (g : C(A, D)) (u v : (A × ↑unitInterval) ⊕ D) : Prop :=
  ∃ a : A, u = Sum.inl (a, 1) ∧ v = Sum.inr (g a)

abbrev MappingCylinder (g : C(A, D)) :=
  Quot (cylinderRel g)

noncomputable def cylinderHeight : (A × ↑unitInterval) ⊕ D → ↑unitInterval :=
  Sum.elim Prod.snd (fun _ => 1)

noncomputable def cylinderProjection (g : C(A, D)) :
    C(MappingCylinder g, ↑unitInterval) :=
  let proj : MappingCylinder g → ↑unitInterval :=
    Quot.lift cylinderHeight fun u v ⟨a, hu, hv⟩ =>
      calc
        cylinderHeight u = 1 := congrArg cylinderHeight hu
        _ = cylinderHeight v := (congrArg cylinderHeight hv).symm
  ⟨proj, continuous_def.mpr fun s hs =>
    show IsOpen (cylinderHeight (A := A) (D := D) ⁻¹' s) from
      hs.preimage (continuous_snd.sumElim continuous_const)⟩

theorem main :
    ∀ (i : C(Y, E)) (q : C(Y, X)) (p : C(E, B)) (f : C(X, B))
      (h : ∀ y : Y, p (i y) = f (q y)),
      IsWeakHomotopyEquivalence (squareComparison i q p f h) ↔
        IsQuasifibration (cylinderProjection (squareComparison i q p f h)) := by
  sorry

end OMA.S_mo_194691
