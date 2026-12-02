import Mathlib

/-!
# Differential Calculus and the De Rham Homotopy Operator

Source: https://mathoverflow.net/questions/105044
Credit: @bufoproover

Let M be a smooth manifold and let Ωᵏ(M) be the real vector space of
smooth k-forms, which may also be viewed as a module over C∞(M).
The de Rham homotopy operator I from Ωᵏ(M × ℝ) to Ωᵏ⁻¹(M) contracts
with the coordinate vector ∂ₜ, pulls back along the slice x ↦ (x, t),
and integrates in t from 0 to 1. The source gives
d ∘ I + I ∘ d = i₁* − i₀* as background, where iⱼ(x) = (x, j).

The questions are how I interacts with interior product by a vector
field on M or on M × ℝ, and how I interacts with exterior product.
Write ω = αₜ + dt ∧ βₜ and η = γₜ + dt ∧ δₜ in horizontal components.
For a smooth vector field X = Yₜ + f ∂ₜ on M × ℝ, the contraction
identity is I(ι_X ω) = −∫₀¹ ι_{Yₜ} βₜ dt. For a smooth vector field Y
on M, lifted to (Y, 0) on the product, it is I(ι_{(Y,0)} ω) = −ι_Y I(ω).
For forms ω and η of degrees p and q, the product identity is
I(ω ∧ η) = ∫₀¹ (βₜ ∧ γₜ + (−1)ᵖ αₜ ∧ δₜ) dt.
The source also invites examples of alternative homotopy operators
with known contraction behavior; the identities concern the specified I.

Manifolds are finite-dimensional, Hausdorff, second-countable real
manifolds without boundary. Forms and vector fields are sections whose
coefficients in tangent coordinates are smooth. A degree-k tensor takes
arguments indexed by Fin k, contraction inserts the vector in slot zero,
and the exterior product is the signed shuffle product. Degrees p, q,
and k range over all natural numbers, including zero. Negative-degree
outputs are zero, represented in pointwise evaluations using truncated
predecessors and a zero value. Wedge terms with a negative-degree factor
are zero. Each identity holds at every point on every tuple of tangent
vectors of the indicated length, with no support restrictions.
-/

namespace OMA.S_mo_105044

open MeasureTheory
open scoped Manifold ContDiff

abbrev SmoothForm {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (k : ℕ) :=
  Subtype (fun a : M → ContinuousAlternatingMap ℝ E ℝ (Fin k) =>
    ∀ x : M,
      ContMDiffOn J
        (modelWithCornersSelf ℝ (ContinuousAlternatingMap ℝ E ℝ (Fin k))) ∞
        (fun y : H =>
          (a ((chartAt H x).symm y)).compContinuousLinearMap
            (show E →L[ℝ] E from
              mfderiv J J (fun z : H => (chartAt H x).symm z) y))
        (chartAt H x).target)

abbrev SmoothVectorField {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  Subtype (fun X : M → E =>
    ∀ x : M,
      ContMDiffOn J (modelWithCornersSelf ℝ E) ∞
        (fun y : H =>
          (show E →L[ℝ] E from
            mfderiv J J (fun z : M => (chartAt H x) z) ((chartAt H x).symm y))
            (X ((chartAt H x).symm y)))
        (chartAt H x).target)

abbrev Alt {V : Type*} [AddCommGroup V] [Module ℝ V] (k : ℕ) :=
  AlternatingMap ℝ V ℝ (Fin k)

noncomputable def contract {V : Type*} [AddCommGroup V] [Module ℝ V] :
    (k : ℕ) → V → Alt (V := V) k → Alt (V := V) k.pred
  | 0, _, _ => 0
  | _n + 1, u, a => a.curryLeft u

noncomputable def contractEval {V : Type*} :
    (k : ℕ) → V → ((Fin k → V) → ℝ) → (Fin k.pred → V) → ℝ
  | 0, _, _, _ => 0
  | _n + 1, u, a, v => a (Fin.cons u v)

noncomputable def horizontal {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (a : Alt (V := V × ℝ) k) : Alt (V := V) k :=
  a.compLinearMap (LinearMap.inl ℝ V ℝ)

noncomputable def vertical {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (a : Alt (V := V × ℝ) k) : Alt (V := V) k.pred :=
  horizontal (contract k (0, 1) a)

noncomputable def wedgeEval {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p q r : ℕ} (a : Alt (V := V) p) (b : Alt (V := V) q)
    (v : Fin r → V) : ℝ := by
  classical
  exact if h : p + q = r then
    (TensorProduct.lid ℝ ℝ)
      ((a.domCoprod b) (fun i => v (Fin.cast h (finSumFinEquiv i))))
  else 0

noncomputable def homotopyEval {M V : Type*} [Zero V] {k : ℕ}
    (a : M × ℝ → (Fin k → V × ℝ) → ℝ) (x : M) (v : Fin k.pred → V) : ℝ :=
  ∫ t in (0 : ℝ)..1, contractEval k (0, 1) (a (x, t)) (fun i => (v i, 0))

theorem main :
    ∀ (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
      [IsManifold (modelWithCornersSelf ℝ E) ∞ M],
    let J := modelWithCornersSelf ℝ E
    let K := J.prod (modelWithCornersSelf ℝ ℝ)
    (∀ (k : ℕ) (a : SmoothForm K (M × ℝ) k) (X : SmoothVectorField K (M × ℝ))
        (x : M) (v : Fin k.pred.pred → E),
      homotopyEval (V := E) (k := k.pred)
          (fun z => contractEval k (X.val z) (fun w => a.val z w)) x v =
        -(∫ t in (0 : ℝ)..1,
          contract k.pred (X.val (x, t)).1
            (vertical (V := E) (a.val (x, t)).toAlternatingMap) v)) ∧
    (∀ (k : ℕ) (a : SmoothForm K (M × ℝ) k) (Y : SmoothVectorField J M)
        (x : M) (v : Fin k.pred.pred → E),
      homotopyEval (V := E) (k := k.pred)
          (fun z => contractEval k (Y.val z.1, (0 : ℝ)) (fun w => a.val z w)) x v =
        -contractEval k.pred (Y.val x)
          (homotopyEval (V := E) (k := k) (fun z w => a.val z w) x) v) ∧
    (∀ (p q : ℕ) (a : SmoothForm K (M × ℝ) p) (b : SmoothForm K (M × ℝ) q)
        (x : M) (v : Fin (p + q).pred → E),
      homotopyEval (V := E) (k := p + q)
          (fun z w =>
            wedgeEval (V := E × ℝ) (a.val z).toAlternatingMap (b.val z).toAlternatingMap w)
          x v =
        ∫ t in (0 : ℝ)..1,
          (if p = 0 then 0 else
            wedgeEval (vertical (V := E) (a.val (x, t)).toAlternatingMap)
              (horizontal (V := E) (b.val (x, t)).toAlternatingMap) v) +
          (-1 : ℝ) ^ p *
            (if q = 0 then 0 else
              wedgeEval (horizontal (V := E) (a.val (x, t)).toAlternatingMap)
                (vertical (V := E) (b.val (x, t)).toAlternatingMap) v)) := by
  sorry

end OMA.S_mo_105044
