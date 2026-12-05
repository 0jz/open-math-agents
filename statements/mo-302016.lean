import Mathlib

/-!
# Isometric immersions of $S^2$ to $S^4$

Source: https://mathoverflow.net/questions/302016
Credit: @bufoproover

Does there exist an isometric immersion of the unit sphere $S^2$ into the unit
sphere $S^4$ that is not an embedding, because it has a self-intersection?

As clarified in the source discussion, the immersion must be at least $C^2$.
For $n = 2$ and $n = 4$, $S^n$ is the sphere of radius one centered at the
origin in real Euclidean space of dimension $n+1$, with coordinates indexed
by `Fin (n + 1)` and with the induced smooth structure. The round inner
product on each tangent space is the pullback of the ambient Euclidean
inner product by the differential of the inclusion.

A solution is a $C^2$ map whose differential preserves the round inner product
for every pair of tangent vectors at every source point. This implies that the
differential is injective, so the map is an immersion. A self-intersection
means that two distinct source points have the same image; no transversality
is required.
-/

namespace OMA.S_mo_302016

open Module
open scoped Manifold

abbrev RoundSphere (n : ℕ) : Type :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

noncomputable def roundInner (n : ℕ) (x : RoundSphere n)
    (v w : TangentSpace (𝓡 n) x) : ℝ :=
  letI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let d := mfderiv (𝓡 n) (𝓡 (n + 1))
    (fun y : RoundSphere n => (y : EuclideanSpace ℝ (Fin (n + 1)))) x
  @inner ℝ (EuclideanSpace ℝ (Fin (n + 1))) _ (d v) (d w)

theorem main :
    letI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (4 + 1))) = 4 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    ∃ f : RoundSphere 2 → RoundSphere 4,
      ContMDiff (𝓡 2) (𝓡 4) 2 f ∧
      (∀ (x : RoundSphere 2) (v w : TangentSpace (𝓡 2) x),
        let d := mfderiv (𝓡 2) (𝓡 4) f x
        roundInner 4 (f x) (d v) (d w) = roundInner 2 x v w) ∧
      (∃ x y : RoundSphere 2, x ≠ y ∧ f x = f y) := by
  sorry

end OMA.S_mo_302016
