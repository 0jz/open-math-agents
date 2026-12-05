import Mathlib

/-!
# Banach spaces: A ball being a subset of the interior of the union of two balls

Source: https://mathoverflow.net/questions/243098
Credit: @bufoproover

Let X be a separable reflexive Banach space and A, B₁, B₂ three closed balls.
The source asks for a handy necessary and sufficient condition for A to be
contained in the norm interior of B₁ ∪ B₂. It does not prescribe a criterion
or a meaning of handy. The first conjunct gives an explicit geometric
criterion: test each point x of A for strict inclusion in either ball or
for a disk about x in a real affine hyperplane, contained in both balls,
with the two centers on opposite sides of the hyperplane. In the zero space,
membership in either closed ball suffices. The scalar field may be real or
complex, the radii in this part are nonnegative, and reflexivity means
surjectivity of the canonical map to the continuous bidual.

The source then offers a concrete fallback. Let n be a positive integer,
Ω a bounded smooth subset of ℝⁿ, and p a computable real with 1 < p < ∞.
Smooth means open with boundary locally straightened to the positive side
of a coordinate hyperplane by a smooth change of coordinates with smooth
inverse. The space Lᵖ(Ω) uses Lebesgue measure restricted to Ω, with functions
identified almost everywhere. Computability of p means that a computable
sequence of rational approximations has error at most 2⁻ᵏ at every index k,
starting at zero.

A cell with center c and rational radius r consists of the points at norm
distance at most r from c. The defining inequality is used for every
rational r, including zero and negative radii. For the suggested finitely
represented centers, use rational piecewise-affine functions. A rational
name (m, d) represents m divided by d + 1, with m an integer and d a natural
number. An affine formula lists its constant and then its coefficients in
coordinate order, starting at zero and ending at n − 1; missing coefficients
are zero and excess ones are ignored. Each piece is guarded by a finite
conjunction of rational affine inequalities against zero, with a true flag
for strict and false for weak. The first matching formula applies, with
zero as the default. A formula has real and imaginary affine components,
with the imaginary component ignored for real scalars.

For each fixed choice of scalar field, n, Ω, and p, is the norm-interior
containment relation on ordered triples of cells recursively enumerable?
If it is recursively enumerable for that choice, is it recursive there?
The last two conjuncts state the affirmative answers separately. In the
Type II setting the inputs in this instance are finite cell names, using
the Mathlib encodings of integers, naturals, booleans, products, and lists.
The semidecision must halt and accept exactly on the triples satisfying
containment; the decision must halt on all triples and return its truth
value. Both must be correct on every name of the same cells. No effective
presentation of Ω is assumed, and neither Ω nor p is an input or an oracle.
The source highlights the infinite-dimensional case without excluding
finite-dimensional spaces.
-/

namespace OMA.S_mo_243098

open MeasureTheory
open scoped BigOperators ContDiff

def PointCriterion (𝕜 : Type*) [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (b₁ b₂ : X) (r₁ r₂ : ℝ) (x : X) : Prop :=
  dist x b₁ < r₁ ∨ dist x b₂ < r₂ ∨
    (Subsingleton X ∧ (dist x b₁ ≤ r₁ ∨ dist x b₂ ≤ r₂)) ∨
    ∃ f : X →L[𝕜] 𝕜,
      let h : X → ℝ := fun y => RCLike.re (f y)
      h b₁ < h x ∧ h x < h b₂ ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ y : X, dist y x < ε → h y = h x →
            dist y b₁ ≤ r₁ ∧ dist y b₂ ≤ r₂

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

def SmoothDomain {n : ℕ} (Ω : Set (Ambient n)) : Prop :=
  IsOpen Ω ∧
    ∀ x ∈ frontier Ω,
      ∃ (i : Fin n) (e : OpenPartialHomeomorph (Ambient n) (Ambient n)),
        x ∈ e.source ∧
          ContDiffOn ℝ ∞ (fun y => e y) e.source ∧
          ContDiffOn ℝ ∞ (fun y => e.symm y) e.target ∧
          (∀ y ∈ e.source, y ∈ Ω ↔ 0 < (e y) i)

abbrev RatCode := ℤ × ℕ

def ratValue (q : RatCode) : ℚ :=
  (q.1 : ℚ) / ((q.2 : ℚ) + 1)

def IsComputableReal (p : ℝ) : Prop :=
  ∃ a : ℕ → RatCode, Computable a ∧
    ∀ k : ℕ, |(ratValue (a k) : ℝ) - p| ≤ (1 / 2 : ℝ) ^ k

abbrev AffineCode := RatCode × List RatCode

abbrev GuardCode := Bool × AffineCode

abbrev CenterCode := List (List GuardCode × (AffineCode × AffineCode))

abbrev CellCode := CenterCode × RatCode

abbrev CellTriple := CellCode × CellCode × CellCode

def cellTriplePrimcodable : Primcodable CellTriple :=
  letI : Primcodable RatCode := inferInstance
  letI : Primcodable AffineCode := inferInstance
  letI : Primcodable (List GuardCode) := inferInstance
  letI : Primcodable CenterCode := inferInstance
  letI : Primcodable CellCode := inferInstance
  letI : Primcodable (CellCode × CellCode) := inferInstance
  inferInstance

noncomputable def affineValue {n : ℕ} (a : AffineCode) (x : Ambient n) : ℝ :=
  (ratValue a.1 : ℝ) +
    ∑ i : Fin n, (ratValue ((a.2[i.val]?).getD (0, 0)) : ℝ) * x i

def guardHolds {n : ℕ} (g : GuardCode) (x : Ambient n) : Prop :=
  if g.1 then affineValue g.2 x < 0 else affineValue g.2 x ≤ 0

noncomputable def centerValue (𝕜 : Type) [RCLike 𝕜] {n : ℕ}
    (d : CenterCode) (x : Ambient n) : 𝕜 := by
  classical
  exact d.foldr
    (fun piece rest =>
      if ∀ g ∈ piece.1, guardHolds g x then
        (RCLike.ofReal (affineValue piece.2.1 x) : 𝕜) +
          (RCLike.ofReal (affineValue piece.2.2 x) : 𝕜) * (@RCLike.I 𝕜 _)
      else rest)
    (0 : 𝕜)

noncomputable def domainVolume {n : ℕ} (Ω : Set (Ambient n)) : Measure (Ambient n) :=
  (volume : Measure (Ambient n)).restrict Ω

noncomputable def cell (𝕜 : Type) [RCLike 𝕜] {n : ℕ}
    (Ω : Set (Ambient n)) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (d : CellCode) : Set (Lp 𝕜 (ENNReal.ofReal p) (domainVolume Ω)) :=
  {x | ∃ c : Lp 𝕜 (ENNReal.ofReal p) (domainVolume Ω),
    Filter.EventuallyEq (ae (domainVolume Ω)) (fun t => c t) (centerValue 𝕜 d.1) ∧
      x ∈ Metric.closedBall c (ratValue d.2 : ℝ)}

def ForLpDomains (P : (CellTriple → Prop) → Prop) : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), 0 < n →
    ∀ (Ω : Set (Ambient n)), Bornology.IsBounded Ω → SmoothDomain Ω →
    ∀ (p : ℝ) (hp : 1 < p), IsComputableReal p →
      letI : Fact (1 ≤ ENNReal.ofReal p) :=
        ⟨by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_of_lt hp)⟩
      P (fun t => cell 𝕜 Ω p t.1 ⊆ interior (cell 𝕜 Ω p t.2.1 ∪ cell 𝕜 Ω p t.2.2))

theorem main :
    letI : Primcodable CellTriple := cellTriplePrimcodable
    (∀ (𝕜 : Type) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X]
        [NormedSpace 𝕜 X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X],
      Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) →
      ∀ (a b₁ b₂ : X) (r r₁ r₂ : ℝ), 0 ≤ r → 0 ≤ r₁ → 0 ≤ r₂ →
        (Metric.closedBall a r ⊆
          interior (Metric.closedBall b₁ r₁ ∪ Metric.closedBall b₂ r₂)) ↔
        ∀ x ∈ Metric.closedBall a r, PointCriterion 𝕜 b₁ b₂ r₁ r₂ x) ∧
    ForLpDomains (fun R => REPred R) ∧
    ForLpDomains (fun R =>
      letI : DecidablePred R := fun t => Classical.propDecidable (R t)
      REPred R → ComputablePred R) := by
  sorry

end OMA.S_mo_243098
