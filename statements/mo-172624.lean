import Mathlib

/-!
# Computing tangent spaces of resolutions to Slodowy slices

Source: https://mathoverflow.net/questions/172624
Credit: @bufoproover

Let G = SLₙ(ℂ), let 𝔤 = 𝔰𝔩ₙ(ℂ), and let 𝒩 be its nilpotent cone.
The Springer resolution consists of pairs (V, x) in which V is a complete
flag and x sends Vᵢ into Vᵢ₋₁ for 1 ≤ i ≤ n. Its projection π forgets V.
For a nilpotent e, choose an 𝔰𝔩₂-triple (e, h, f) and set
S = e + Z𝔤(f). Given t = (V, x) in the smooth inverse image of S ∩ 𝒩,
what is its tangent space as a subspace of the tangent space to the
Springer resolution? The two-block case motivates the question but is
not imposed as a hypothesis.

Here n is positive. The steps of a complete flag are indexed from 0
through n, with Vᵢ spanned by the first i members of an adapted basis.
Tangent vectors are dual-number incidence points reducing to t.
The same adapted-basis convention defines complete flags over the dual
numbers. Flag lowering already implies nilpotence, so there is no
additional nilpotence condition on the incidence points.

Write 𝔟ₜ for the trace-zero flag stabilizer and 𝔫ₜ for its flag-lowering
nilpotent radical. To express the answer in the requested direct sum
(𝔤/𝔟ₜ) ⊕ 𝔫ₜ, identify 𝔤/𝔟ₜ with 𝔫ₜ* by the trace pairing and choose
a linear section s of the quotient. For a pair (q, w) in the direct
sum put u = s(q). Its coordinates transport the constant flag and
x + εw by 1 + εu, acting on the matrix by conjugation. The answer is
the kernel of (q, w) ↦ [f, w + [u, x]]: the coordinate map sends this
kernel bijectively onto all dual-number points of the slice incidence
variety reducing to t.
-/

namespace OMA.S_mo_172624

abbrev Mat (R : Type) (n : ℕ) := Matrix (Fin n) (Fin n) R

abbrev Sl (n : ℕ) := ↥(LieAlgebra.SpecialLinear.sl (Fin n) ℂ)

abbrev FlagFamily (R : Type) [CommRing R] (n : ℕ) :=
  Fin (n + 1) → Submodule R (Fin n → R)

def IsFullFlag {R : Type} [CommRing R] {n : ℕ} (V : FlagFamily R n) : Prop :=
  ∃ b : Module.Basis (Fin n) R (Fin n → R), V = b.flag

noncomputable def mapsInto {R : Type} [CommRing R] {n : ℕ}
    (P Q : Submodule R (Fin n → R)) : Submodule R (Mat R n) where
  carrier := {A | ∀ v ∈ P, Matrix.toLin' A v ∈ Q}
  zero_mem' := by
    intro v hv
    change Matrix.toLin' (0 : Mat R n) v ∈ Q
    simpa only [map_zero, LinearMap.zero_apply] using Q.zero_mem
  add_mem' := by
    intro A B hA hB v hv
    change Matrix.toLin' (A + B) v ∈ Q
    simpa only [map_add, LinearMap.add_apply] using Q.add_mem (hA v hv) (hB v hv)
  smul_mem' := by
    intro c A hA v hv
    change Matrix.toLin' (c • A) v ∈ Q
    simpa only [map_smul, LinearMap.smul_apply] using Q.smul_mem c (hA v hv)

def IsSlicePoint {R : Type} [CommRing R] {n : ℕ}
    (e f : Mat R n) (V : FlagFamily R n) (x : Mat R n) : Prop :=
  IsFullFlag V ∧ Matrix.trace x = 0 ∧
    (∀ i : Fin n, x ∈ mapsInto (V i.succ) (V i.castSucc)) ∧
    Commute f (x - e)

noncomputable def borel {n : ℕ} (V : FlagFamily ℂ n) : Submodule ℂ (Sl n) :=
  (⨅ i : Fin (n + 1), mapsInto (V i) (V i)).comap
    (SMulMemClass.subtype (LieAlgebra.SpecialLinear.sl (Fin n) ℂ))

noncomputable def nilradical {n : ℕ} (V : FlagFamily ℂ n) : Submodule ℂ (Sl n) :=
  (⨅ i : Fin n, mapsInto (V i.succ) (V i.castSucc)).comap
    (SMulMemClass.subtype (LieAlgebra.SpecialLinear.sl (Fin n) ℂ))

abbrev FlagDirection {n : ℕ} (V : FlagFamily ℂ n) := Sl n ⧸ borel V

abbrev SpringerDirection {n : ℕ} (V : FlagFamily ℂ n) :=
  FlagDirection V × ↥(nilradical V)

abbrev D := DualNumber ℂ

def constantMatrix {n : ℕ} (A : Mat ℂ n) : Mat D n :=
  A.map (algebraMap ℂ D)

def sliceTangent {n : ℕ} (e f x : Mat ℂ n) (V : FlagFamily ℂ n) :
    Set (FlagFamily D n × Mat D n) :=
  {p | IsSlicePoint (constantMatrix e) (constantMatrix f) p.1 p.2 ∧
    (∀ i : Fin (n + 1),
      Set.image (fun (v : Fin n → D) j => TrivSqZeroExt.fst (v j))
        (p.1 i : Set (Fin n → D)) = (V i : Set (Fin n → ℂ))) ∧
    p.2.map TrivSqZeroExt.fst = x}

noncomputable def dualPoint {n : ℕ} (V : FlagFamily ℂ n) (x : Sl n)
    (s : FlagDirection V →ₗ[ℂ] Sl n) (p : SpringerDirection V) :
    FlagFamily D n × Mat D n :=
  let a : Mat D n := (DualNumber.eps : D) • constantMatrix (s p.1 : Mat ℂ n)
  let b : Mat D n :=
    constantMatrix (x : Mat ℂ n) +
      (DualNumber.eps : D) • constantMatrix (p.2.val : Mat ℂ n)
  (fun i =>
    (Submodule.span D
      (Set.image (fun (v : Fin n → ℂ) j => algebraMap ℂ D (v j))
        (V i : Set (Fin n → ℂ)))).map (Matrix.toLin' (1 + a)),
    (1 + a) * b * (1 - a))

noncomputable def sliceLinearization {n : ℕ} {V : FlagFamily ℂ n} (f x : Sl n)
    (s : FlagDirection V →ₗ[ℂ] Sl n) : SpringerDirection V →ₗ[ℂ] Sl n :=
  let ax : Sl n →ₗ[ℂ] Sl n := LieAlgebra.ad ℂ (Sl n) x
  let af : Sl n →ₗ[ℂ] Sl n := LieAlgebra.ad ℂ (Sl n) f
  af.comp (((-ax).comp s).coprod (nilradical V).subtype)

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (e h f : Sl n), IsNilpotent (e : Mat ℂ n) → IsSl2Triple h e f →
    ∀ (V : FlagFamily ℂ n) (x : Sl n),
      IsSlicePoint (e : Mat ℂ n) (f : Mat ℂ n) V (x : Mat ℂ n) →
    ∀ (s : FlagDirection V →ₗ[ℂ] Sl n),
      Function.RightInverse s (borel V).mkQ →
      Set.BijOn (dualPoint V x s)
        (LinearMap.ker (sliceLinearization (V := V) f x s) :
          Set (SpringerDirection V))
        (sliceTangent (e : Mat ℂ n) (f : Mat ℂ n) (x : Mat ℂ n) V) := by
  sorry

end OMA.S_mo_172624
