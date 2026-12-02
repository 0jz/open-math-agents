import Mathlib

/-!
# Convexified threshold of a function

Source: https://mathoverflow.net/questions/101589
Credit: @bufoproover

Given a Lebesgue-integrable function `f` on the plane, with `0 ≤ f ≤ 1`
pointwise and `f(x,y) = 0` when `x² + y² ≥ R`, find a binary function
minimizing the integral of `|f - c|` over `x² + y² < R` among binary
functions with convex support. Without the convexity constraint, one can
take zero where `f < 1/2` and one where `f ≥ 1/2`. We use the displayed
absolute-value loss. Support means the set where the function is one;
the empty support is allowed. The radius parameter `R` is real, so the
integration region is empty when `R ≤ 0`. The binary output is the
indicator of the constructed set, and the comparison is with all convex
supports, not just compact ones.

In the discrete analogue, the distinct sample points are indexed by
`Fin N`, with source index `i.val + 1`, and `v i ∈ [0,1]` is the value at
`p i`. Find a convex polygon minimizing the sum of `1 - v i` over samples
inside and `v i` over samples outside. There is no positive lower bound
on `N`. A polygon is a filled convex hull of finitely many points with
nonempty interior. Boundary points count as inside, and vertices need
not be sample points.

The continuous construction minimizes the loss over nonempty grid hulls
at each dyadic scale in a square containing the disk. To specify an exact
limit, at stage `n + 1` discard indices below `n + 1` and retain the
indices within Hausdorff distance `2⁻⁽ⁿ⁺¹⁾` of the first remaining hull
whose neighborhood contains infinitely many remaining indices. Use the
least retained index at each stage, and take the points whose distances
to these selected hulls tend to zero. This is a limiting construction,
not a finite-time algorithm for an unspecified representation of `f`.

The discrete construction enumerates sample subsets and tests whether
their hulls contain exactly those samples. It takes a least-loss passing
subset, then adds a triangle at a selected vertex, testing successive
dyadic scales until the sample membership is unchanged. For the empty
subset it places a triangle beyond the samples. Finite loss scans keep
the incumbent on ties. Neither part requires uniqueness or a runtime
bound.
-/

namespace OMA.S_mo_101589

open Filter MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def point (x y : ℝ) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x else y)

def disk (R : ℝ) : Set Plane :=
  {x | ‖x‖ ^ 2 < R}

noncomputable def thresholdLoss (R : ℝ) (f : Plane → ℝ) (S : Set Plane) : ℝ :=
  integral (volume.restrict (disk R))
    (fun x => |f x - S.indicator (fun _ => (1 : ℝ)) x|)

noncomputable def leastCost {α : Type*}
    (cost : α → ℝ) (initial : α) (candidates : Finset α) : α := by
  classical
  exact candidates.toList.foldl
    (fun a b => if cost b < cost a then b else a) initial

noncomputable def squareGrid (R : ℝ) (n : ℕ) : Finset Plane := by
  classical
  let m : ℕ := 2 ^ n
  let coordinates := Finset.range (2 * m + 1)
  let w : ℕ → ℝ := fun i => (1 + |R|) * ((i : ℝ) / (m : ℝ) - 1)
  exact (coordinates.product coordinates).image (fun ij => point (w ij.1) (w ij.2))

noncomputable def gridMinimizer (R : ℝ) (f : Plane → ℝ) (n : ℕ) : Set Plane := by
  classical
  let hull := fun V : Finset Plane => convexHull ℝ (V : Set Plane)
  let candidates := (squareGrid R n).powerset.filter (fun V => V.Nonempty)
  exact hull (leastCost (fun V => thresholdLoss R f (hull V)) {0} candidates)

noncomputable def retainedIndices (A : ℕ → Set Plane) : ℕ → Set ℕ
  | 0 => Set.univ
  | n + 1 =>
    let I : Set ℕ := {j ∈ retainedIndices A n | n + 1 ≤ j}
    let near : ℕ → Set ℕ := fun k =>
      {j ∈ I | Metric.hausdorffDist (A j) (A k) ≤ 1 / (2 : ℝ) ^ (n + 1)}
    near (sInf {k ∈ I | (near k).Infinite})

noncomputable def continuousThreshold (R : ℝ) (f : Plane → ℝ) : Set Plane :=
  let A := gridMinimizer R f
  {x | Tendsto (fun n => Metric.infDist x (A (sInf (retainedIndices A n))))
      atTop (nhds (0 : ℝ))}

def IsConvexPolygon (P : Set Plane) : Prop :=
  (interior P).Nonempty ∧ ∃ V : Finset Plane, P = convexHull ℝ (V : Set Plane)

noncomputable def patternLoss {N : ℕ} (v : Fin N → ℝ) (I : Finset (Fin N)) : ℝ :=
  Finset.sum I (fun i => 1 - v i) +
    Finset.sum (Finset.univ.filter (fun i => i ∉ I)) v

noncomputable def polygonLoss {N : ℕ}
    (p : Fin N → Plane) (v : Fin N → ℝ) (P : Set Plane) : ℝ := by
  classical
  exact patternLoss v (Finset.univ.filter (fun i => p i ∈ P))

def sampleHull {N : ℕ} (p : Fin N → Plane) (I : Finset (Fin N)) : Set Plane :=
  convexHull ℝ (p '' (I : Set (Fin N)))

noncomputable def polygonForPattern {N : ℕ}
    (p : Fin N → Plane) (I : Finset (Fin N)) : Set Plane :=
  match I.toList.head? with
  | none =>
    let b := 1 + Finset.sum Finset.univ (fun i => ‖p i‖)
    convexHull ℝ ({point b 0, point (b + 1) 0, point b 1} : Set Plane)
  | some i =>
    let expanded : ℕ → Set Plane := fun k =>
      let r : ℝ := 1 / (2 : ℝ) ^ k
      convexHull ℝ ((p '' (I : Set (Fin N))) ∪ {p i + point r 0, p i + point 0 r})
    expanded (sInf {k | ∀ j : Fin N, p j ∈ expanded k ↔ p j ∈ sampleHull p I})

noncomputable def discreteThreshold {N : ℕ} (p : Fin N → Plane) (v : Fin N → ℝ) :
    Set Plane := by
  classical
  let patterns := (Finset.univ : Finset (Fin N)).powerset.filter
    (fun I => ∀ j : Fin N, p j ∈ sampleHull p I ↔ j ∈ I)
  exact polygonForPattern p (leastCost (patternLoss v) ∅ patterns)

theorem main :
    (∀ (R : ℝ) (f : Plane → ℝ),
      Integrable f volume →
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      (∀ x, R ≤ ‖x‖ ^ 2 → f x = 0) →
      let S := continuousThreshold R f
      Convex ℝ S ∧ IsCompact S ∧
        ∀ T : Set Plane, Convex ℝ T → thresholdLoss R f S ≤ thresholdLoss R f T) ∧
    (∀ (N : ℕ) (p : Fin N → Plane) (v : Fin N → ℝ),
      Function.Injective p →
      (∀ i, 0 ≤ v i ∧ v i ≤ 1) →
      let P := discreteThreshold p v
      IsConvexPolygon P ∧
        ∀ Q : Set Plane, IsConvexPolygon Q → polygonLoss p v P ≤ polygonLoss p v Q) := by
  sorry

end OMA.S_mo_101589
