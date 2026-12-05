import Mathlib

/-!
# 2D Stochastic Navier Stokes equations with Navier boundary condition

Source: https://mathoverflow.net/questions/323628
Credit: @bufoproover

On a bounded domain `Ω ⊆ ℝ²`, consider the stochastic Navier–Stokes equation
`du = (Δu − u · ∇u − ∇p) dt + Φ dW` with additive white noise. In the
Da Prato–Debussche decomposition, `z` solves the corresponding stochastic
heat equation and `v = u − z` satisfies
`vₜ − Δv + (v + z) · ∇(v + z) + ∇p = 0`. What boundary condition does `v`
satisfy if `u · n = 0` and `2D(u)n · τ + α u · τ = 0` on `∂Ω`?
Here `α > 0` is constant, `n` and `τ` are the unit normal and tangent,
`D(w) = (∇w + (∇w)ᵀ)/2`, and the stress tensor of `u` has entries
`Tᵢⱼ = −δᵢⱼ p + 2Dᵢⱼ(u)`.

The normal datum and the tangential Navier datum of `v` are, separately,
the negatives of the corresponding data of `z` wherever those data are
defined. In particular, `v` inherits the homogeneous conditions if `z`
has them. The question does not specify a boundary realization for `z`,
so it does not determine those data independently of that choice.

A domain is nonempty, open, and connected, its boundary is the
topological frontier, and the plane has coordinates indexed by `Fin 2`.
The pointwise statement uses the same prescribed orthonormal normal and
tangent at the boundary point for all three fields, without choosing a
notion of tangent at nonsmooth points. At a fixed time and noise
realization, the normal formula uses only the boundary values. For the
classical derivative formula, the Jacobian is the Fréchet derivative
within `closure Ω`, and transpose is the Euclidean adjoint.

The trace formulation uses the graphs of the two trace operations as
real submodules, with separate domains and data spaces allowed for the
normal velocity and the full tangential Navier expression. It applies
also to a chosen weak interpretation with linear traces, without
requiring pointwise Jacobians. Neither formulation asserts existence of
traces for the unspecified stochastic heat solution.
-/

namespace OMA.S_mo_323628

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def navierSlip (α : ℝ) (w n τ : Plane)
    (A : Plane →L[ℝ] Plane) : ℝ :=
  inner ℝ (A n + (ContinuousLinearMap.adjoint A) n) τ + α * inner ℝ w τ

theorem main :
    ∀ (Ω : Set Plane) (hOpen : IsOpen Ω) (hConnected : IsConnected Ω)
      (hBounded : Bornology.IsBounded Ω) (α : ℝ) (hα : 0 < α),
      (∀ (u z : Plane → Plane),
        let v : Plane → Plane := fun x => u x - z x
        ∀ (x : Plane), x ∈ frontier Ω →
          ∀ (n τ : Plane), ‖n‖ = 1 → ‖τ‖ = 1 → inner ℝ n τ = 0 →
            (inner ℝ (u x) n = 0 →
              inner ℝ (v x) n = -(inner ℝ (z x) n)) ∧
            (∀ (Au Az : Plane →L[ℝ] Plane),
              HasFDerivWithinAt u Au (closure Ω) x →
              HasFDerivWithinAt z Az (closure Ω) x →
              navierSlip α (u x) n τ Au = 0 →
              HasFDerivWithinAt v (Au - Az) (closure Ω) x ∧
                navierSlip α (v x) n τ (Au - Az) =
                  -(navierSlip α (z x) n τ Az))) ∧
      (∀ (V N S : Type*) [AddCommGroup V] [Module ℝ V]
        [AddCommGroup N] [Module ℝ N] [AddCommGroup S] [Module ℝ S]
        (normalTrace : Submodule ℝ (V × N))
        (slipTrace : Submodule ℝ (V × S)) (u z : V),
        let v := u - z
        ((u, 0) ∈ normalTrace →
          ∀ a : N, ((v, -a) ∈ normalTrace ↔ (z, a) ∈ normalTrace)) ∧
        ((u, 0) ∈ slipTrace →
          ∀ b : S, ((v, -b) ∈ slipTrace ↔ (z, b) ∈ slipTrace))) := by
  sorry

end OMA.S_mo_323628
