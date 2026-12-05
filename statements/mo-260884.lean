import Mathlib

/-!
# Are there obstructions to refining partially coherent natural transformations up-to-homotopy between quasicategories?

Source: https://mathoverflow.net/questions/260884
Credit: @bufoproover

Let `Q` be a simplicial set, let `R` be a quasicategory, and let `f, g : Q ⟶ R`
be simplicial maps. The quasicategory condition is that every horn of
dimension `n` with missing face `i` satisfying `0 < i < n` has a filler.

For each `n ≥ 0`, write `Δ[n]` for the standard simplex with vertices
`0, …, n`. An `n`-simplex of the partially coherent arrow simplicial set
`R^{∼Δ[1]}` is a 1-simplex of the nerve of `Ho(R^{Δ[n]})`: it consists of
two `n`-simplices of `R` and the homotopy class of an edge between them
in `R^{Δ[n]}`. Restriction along `Δ[m] ⟶ Δ[n]` is induced by
precomposition in the exponential. The homotopy category is taken after
exponentiating, not before.

A natural transformation up to homotopy from `f` to `g` is a simplicial
map `α : Q ⟶ R^{∼Δ[1]}` whose source and target in each degree are given
by `f` and `g`, respectively. The source is vertex `0`, obtained by
deleting vertex `1`, and the target is vertex `1`, obtained by deleting
vertex `0`. An `n`-simplex of `R` is identified with a vertex of
`R^{Δ[n]}` by viewing it as a map `Δ[n] ⟶ R` and currying its composite
with the projection `Δ[n] × Δ[0] ⟶ Δ[n]`.

We use the presentation of `R^{Δ[1]}` whose `n`-simplices are the edges
of `R^{Δ[n]}`. Both presentations describe maps `Δ[n] × Δ[1] ⟶ R`,
with the product factors exchanged when necessary. The map
`H : R^{Δ[1]} ⟶ R^{∼Δ[1]}` sends each edge to its homotopy class.

Can every such `α` be lifted to `R^{Δ[1]}`? A lift is a simplicial map
`β : Q ⟶ R^{Δ[1]}` with `β ≫ H = α` as an equality of simplicial maps.
The source suggests proving that `H` is a trivial fibration as a
sufficient condition.
-/

namespace OMA.S_mo_260884

open CategoryTheory Opposite SSet

noncomputable def simplexPowers (R : SSet.{0}) : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  SSet.stdSimplex.op ⋙ (MonoidalClosed.internalHom (C := SSet.{0})).flip.obj R

noncomputable def powerNerves (R : SSet.{0}) : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  simplexPowers R ⋙ (hoFunctor ⋙ nerveFunctor)

abbrev edgeEvaluation :=
  SSet.evaluation.obj (Opposite.op (SimplexCategory.mk 1))

noncomputable def coherentArrows (R : SSet.{0}) : SSet.{0} :=
  simplexPowers R ⋙ edgeEvaluation

noncomputable def partiallyCoherentArrows (R : SSet.{0}) : SSet.{0} :=
  powerNerves R ⋙ edgeEvaluation

noncomputable def arrowClassMap (R : SSet.{0}) :
    coherentArrows R ⟶ partiallyCoherentArrows R :=
  Functor.whiskerRight
    (Functor.whiskerLeft (simplexPowers R) nerveAdjunction.unit) edgeEvaluation

noncomputable def vertexClass (R : SSet.{0}) (n : ℕ)
    (x : R.obj (Opposite.op (SimplexCategory.mk n))) :
    ((powerNerves R).obj (Opposite.op (SimplexCategory.mk n))).obj
      (Opposite.op (SimplexCategory.mk 0)) :=
  let A : SSet.{0} := SSet.stdSimplex.obj (SimplexCategory.mk n)
  let D : SSet.{0} := SSet.stdSimplex.obj (SimplexCategory.mk 0)
  let P : SSet.{0} := (ihom A).obj R
  let h : A ⟶ R := SSet.yonedaEquiv.symm x
  let v : P.obj (Opposite.op (SimplexCategory.mk 0)) :=
    SSet.yonedaEquiv
      ((ihom.adjunction A).homEquiv D R (CartesianMonoidalCategory.fst A D ≫ h))
  ((nerveAdjunction.unit.app P).app (Opposite.op (SimplexCategory.mk 0))) v

def HasEndpoints {Q R : SSet.{0}} (f g : Q ⟶ R)
    (α : Q ⟶ partiallyCoherentArrows R) : Prop :=
  ∀ (n : ℕ) (x : Q.obj (Opposite.op (SimplexCategory.mk n))),
    let k := Opposite.op (SimplexCategory.mk n)
    let N := (powerNerves R).obj k
    let a := (α.app k) x
    (N.map (SimplexCategory.δ (1 : Fin 2)).op) a = vertexClass R n ((f.app k) x) ∧
      (N.map (SimplexCategory.δ (0 : Fin 2)).op) a = vertexClass R n ((g.app k) x)

theorem main :
    ∀ (Q R : SSet.{0}), R.Quasicategory →
      ∀ (f g : Q ⟶ R) (α : Q ⟶ partiallyCoherentArrows R),
        HasEndpoints f g α →
          ∃ β : Q ⟶ coherentArrows R, β ≫ arrowClassMap R = α := by
  sorry

end OMA.S_mo_260884
