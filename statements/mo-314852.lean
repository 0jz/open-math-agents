import Mathlib

/-!
# Asymptotic behaviour of principal eigenfunctions and large deviations

Source: https://mathoverflow.net/questions/314852
Credit: @bufoproover

Let Ω = (0,1). Fix a weight Θ that is positive on Ω and vanishes linearly
at both endpoints, for example Θ(x) = x(1 − x). Linear vanishing means
that Θ is zero at both endpoints and that its one-sided derivatives
at 0 and 1 are strictly positive and strictly negative, respectively.
Let Φ be a fixed potential, smooth up to the boundary, meaning C∞ on [0,1].

For each real κ > 0, let uκ and vκ be the positive principal eigenfunctions
of the forward and adjoint problems with common eigenvalue λκ. Writing
wκ = Θuκ, the equations on Ω are
−κ wκ″ − (wκ Φ′)′ = λκ uκ and
−κ Θ vκ″ + Θ Φ′ vκ′ = λκ vκ.
The equations are classical: uκ is continuous on Ω, wκ and vκ are C²
on Ω, and the derivatives in the equations are taken on Ω. The principal
pair is specified by strict positivity of uκ and vκ on Ω. The Dirichlet
conditions require zero continuous traces of wκ and vκ at both endpoints;
no boundary value is prescribed for uκ itself.

Normalize by ∫Ω uκ dx = 1 and ∫Ω uκvκ dx = 1, where dx is Lebesgue
measure on Ω. Do the probability measures πκ = uκvκ dx satisfy a large
deviation principle on Ω at speed 1/κ, with rate function equal to the
prescribed potential Φ itself, without any additive normalization?

The affirmative assertion is that, as κ tends to zero through positive
reals, liminf κ log πκ(G) ≥ −inf_G Φ for every relatively open G in Ω,
and limsup κ log πκ(F) ≤ −inf_F Φ for every relatively closed F in Ω.
Here log 0 = −∞ and the infimum of the empty set is +∞.
-/

namespace OMA.S_mo_314852

open Set Filter MeasureTheory
open scoped ContDiff

abbrev Ω : Set ℝ := Ioo 0 1

def LinearlyVanishingWeight (Θ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Ω, 0 < Θ x) ∧
  Θ 0 = 0 ∧ Θ 1 = 0 ∧
  ∃ a b : ℝ, 0 < a ∧ b < 0 ∧
    HasDerivWithinAt Θ a (Icc 0 1) 0 ∧
    HasDerivWithinAt Θ b (Icc 0 1) 1

def PrincipalPair (Θ Φ : ℝ → ℝ) (κ eig : ℝ) (u v : ℝ → ℝ) : Prop :=
  let w : ℝ → ℝ := fun x => Θ x * u x
  ContinuousOn u Ω ∧
  ContDiffOn ℝ 2 w Ω ∧ ContDiffOn ℝ 2 v Ω ∧
  ContinuousOn w (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧
  w 0 = 0 ∧ w 1 = 0 ∧ v 0 = 0 ∧ v 1 = 0 ∧
  ∀ x ∈ Ω,
    0 < u x ∧ 0 < v x ∧
    (-κ * iteratedDerivWithin 2 w Ω x -
      derivWithin (fun y => w y * derivWithin Φ Ω y) Ω x = eig * u x) ∧
    (-κ * Θ x * iteratedDerivWithin 2 v Ω x +
      Θ x * derivWithin Φ Ω x * derivWithin v Ω x = eig * v x)

noncomputable def omegaVolume : Measure Ω :=
  Measure.comap (fun x : Ω => (x : ℝ)) (volume : Measure ℝ)

noncomputable def eigenMeasure (u v : ℝ → ℝ) : Measure Ω :=
  omegaVolume.withDensity (fun x => ENNReal.ofReal (u (x : ℝ) * v (x : ℝ)))

def HasPotentialLDP (π : ℝ → Measure Ω) (Φ : ℝ → ℝ) : Prop :=
  let rightZero : Filter ℝ := nhdsWithin 0 (Ioi 0)
  let scaledLog := fun (A : Set Ω) (κ : ℝ) => (κ : EReal) * ENNReal.log (π κ A)
  let rateInf := fun A : Set Ω => sInf ((fun x : Ω => (Φ (x : ℝ) : EReal)) '' A)
  (∀ G : Set Ω, IsOpen G → -(rateInf G) ≤ liminf (scaledLog G) rightZero) ∧
  (∀ F : Set Ω, IsClosed F → limsup (scaledLog F) rightZero ≤ -(rateInf F))

theorem main :
    ∀ (Θ Φ : ℝ → ℝ) (eig : ℝ → ℝ) (u v : ℝ → ℝ → ℝ),
      LinearlyVanishingWeight Θ →
      ContDiffOn ℝ ∞ Φ (Icc 0 1) →
      (∀ κ : ℝ, 0 < κ →
        PrincipalPair Θ Φ κ (eig κ) (u κ) (v κ) ∧
        (∫ x : Ω, u κ (x : ℝ) ∂omegaVolume) = 1 ∧
        IsProbabilityMeasure (eigenMeasure (u κ) (v κ))) →
      HasPotentialLDP (fun κ => eigenMeasure (u κ) (v κ)) Φ := by
  sorry

end OMA.S_mo_314852
