import Mathlib

/-!
# MO 57165: the tangent bundle of a hypersurface and the Gauss map

Source: https://mathoverflow.net/questions/57165
Credit: @mjkang-estrella

The question. For a hypersurface `M` of Euclidean space `ℝ^(n+1)` with Gauss map
`ν : M → S^n` (the unit normal), is the tangent bundle `TM` the bundle induced (pulled back) from
the tangent bundle of the unit sphere by `ν`? If so, the Levi-Civita connection of `S^n` induces
(by pullback) a connection on `TM`; under which conditions does it coincide with the connection
that `M` inherits from its embedding in Euclidean space?

Answer formalized here: yes, and always. The fibre of `ν^* TS^n` at `p` is `T_(ν p) S^n`, which is
the same linear subspace of `ℝ^(n+1)` as `T_p M` (both are the orthogonal complement of `ν p`), so
the identity on vectors identifies the two bundles; and for every vector field `W` on the sphere,
the induced connection of `M` applied to the pulled back section `W ∘ ν` equals the Levi-Civita
connection of the sphere applied to `W` in the direction `dν(X)`, which is the defining property
of the pullback connection.

Already answered on MathOverflow: yes, by the answer that computes with adapted orthonormal frames
(it shows both claims); another answer there (score -2) says no, which the statement below refutes.

Encoding choices.
* The ambient space is `EuclideanSpace ℝ (Fin (n + 1))`, and `S^n` is Mathlib's unit sphere with
  its standard manifold structure (model `EuclideanSpace ℝ (Fin n)`).
* An oriented hypersurface is given as a regular level set `M = F⁻¹(0)` of a `C²` function
  `F : ℝ^(n+1) → ℝ` with nonzero derivative at every point of `M`; every oriented hypersurface is
  locally of this form, and all claims are pointwise or first order at a point. Its Gauss map is
  `ν = ∇F / ‖∇F‖` (`gauss F`), the unit normal; the opposite orientation `-ν` is handled the
  same way by replacing `F` with `-F`.
* `T_p M` is Mathlib's tangent cone `tangentConeAt ℝ M p` (the intrinsic set of tangent vectors
  of the subset `M` at `p`); part (1) also identifies it with `ker dF(p)`.
* `T_q S^n` (`sphereTangent q`) is the image in `ℝ^(n+1)` of the differential of the inclusion
  of the sphere at `q`, computed with Mathlib's manifold structure on the sphere.
* Connections of submanifolds of Euclidean space are computed on ambient extensions of vector
  fields: the induced (Levi-Civita) connection of `M` is `∇^M_X Y = proj_(T_p M) (dY(p) X)`,
  and the Levi-Civita connection of the sphere is `∇^S_V W = proj_(T_q S^n) (dW(q) V)`
  (`Submodule.starProjection` is the orthogonal projection as a map to `ℝ^(n+1)`; in `main`,
  `T_p M` appears as `kerD F p`, which part (1) shows equals the tangent cone).
* The pullback connection `ν^* ∇^S` is characterized by `(ν^* ∇^S)_X (W ∘ ν) = ∇^S_(dν X) W`
  for vector fields `W` on the sphere; since sections of this form span `ν^* TS^n` and both
  sides satisfy the Leibniz rule, part (2) says exactly that `ν^* ∇^S = ∇^M` under the
  identification of part (1).
-/

namespace OMA.S_mo_57165

open Metric Manifold

/-- The Gauss map (unit normal) of the level hypersurface `F = 0`, `ν = ∇F / ‖∇F‖`. -/
noncomputable def gauss {n : ℕ} (F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ‖gradient F x‖⁻¹ • gradient F x

open Classical in
/-- The tangent space `T_q S^n` of the unit sphere at `q`, as a subspace of `ℝ^(n+1)`: the range
of the differential of the inclusion `S^n → ℝ^(n+1)` (and `⊥` if `q` is not on the sphere). -/
noncomputable def sphereTangent {n : ℕ} (q : EuclideanSpace ℝ (Fin (n + 1))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  if h : q ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 then
    (mvfderiv (𝓡 n) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) ⟨q, h⟩).range
  else ⊥

/-- The subspace `ker dF(p)` of `ℝ^(n+1)`. -/
noncomputable def kerD {n : ℕ} (F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  LinearMap.ker (fderiv ℝ F p : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] ℝ)

/-- (1) `T_p M = ker dF(p) = T_(ν p) S^n` at every point `p` of the hypersurface, and
(2) the induced connection of `M` on pulled back sections `W ∘ ν` equals the Levi-Civita
connection of the sphere along `dν`. -/
theorem main : ∀ (n : ℕ) (F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), ContDiff ℝ 2 F →
    (∀ p, F p = 0 → fderiv ℝ F p ≠ 0) →
    (∀ p, F p = 0 →
      tangentConeAt ℝ {x | F x = 0} p = (kerD F p : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      kerD F p = sphereTangent (gauss F p)) ∧
    (∀ W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      Differentiable ℝ W →
      (∀ q ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W q ∈ sphereTangent q) →
      ∀ p, F p = 0 → ∀ X ∈ kerD F p,
        (kerD F p).starProjection (fderiv ℝ (W ∘ gauss F) p X) =
          (sphereTangent (gauss F p)).starProjection
            (fderiv ℝ W (gauss F p) (fderiv ℝ (gauss F) p X))) := by
  sorry

end OMA.S_mo_57165
