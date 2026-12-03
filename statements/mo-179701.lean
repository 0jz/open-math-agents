import Mathlib
/-! # Helmholtz equation Poynting vector integral
https://mathoverflow.net/questions/179701

A counterexample in the compact convex triangular prism 0 ≤ y ≤ x ≤ π,
0 ≤ z ≤ π. The volume integral is written in Cartesian coordinates.
Normals need not be normalized in the homogeneous boundary conditions.
-/
namespace OMA.S_mo_179701
open Real
abbrev Field (K : Type) := ℝ → ℝ → ℝ → Fin 3 → K
noncomputable def dx {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] (f : Field K) (i : Fin 3) (x y z : ℝ) := deriv (fun t => f t y z i) x
noncomputable def dy {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] (f : Field K) (i : Fin 3) (x y z : ℝ) := deriv (fun t => f x t z i) y
noncomputable def dz {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] (f : Field K) (i : Fin 3) (x y z : ℝ) := deriv (fun t => f x y t i) z
noncomputable def curl (f : Field ℂ) (x y z : ℝ) : Fin 3 → ℂ := ![dy f 2 x y z - dz f 1 x y z, dz f 0 x y z - dx f 2 x y z, dx f 1 x y z - dy f 0 x y z]
noncomputable def divg (f : Field ℂ) (x y z : ℝ) := dx f 0 x y z + dy f 1 x y z + dz f 2 x y z
noncomputable def cross (u v : Fin 3 → ℂ) : Fin 3 → ℂ := ![u 1*v 2-u 2*v 1,u 2*v 0-u 0*v 2,u 0*v 1-u 1*v 0]
noncomputable def momentum (E B : Field ℂ) : Fin 3 → ℂ := fun i => ∫ z in 0..π, ∫ y in 0..π, ∫ x in y..π, cross (E x y z) (fun j => star (B x y z j)) i

theorem main : ∃ (ω : ℝ) (E B : Field ℂ), 0 < ω ∧
 (∀ i : Fin 3, ContDiff ℝ ⊤ (fun p : Fin 3 → ℝ => E (p 0) (p 1) (p 2) i) ∧ ContDiff ℝ ⊤ (fun p : Fin 3 → ℝ => B (p 0) (p 1) (p 2) i)) ∧
 (∀ x y z, curl E x y z = (Complex.I * ω) • B x y z ∧ curl B x y z = (-Complex.I * ω) • E x y z ∧ divg E x y z = 0 ∧ divg B x y z = 0) ∧
 (∀ x y z, (E π y z 1 = 0 ∧ E π y z 2 = 0 ∧ B π y z 0 = 0) ∧
 (E x 0 z 0 = 0 ∧ E x 0 z 2 = 0 ∧ B x 0 z 1 = 0) ∧
 (E x x z 0 + E x x z 1 = 0 ∧ E x x z 2 = 0 ∧ B x x z 0 = B x x z 1) ∧
 (∀ h ∈ ({0,π} : Set ℝ), E x y h 0 = 0 ∧ E x y h 1 = 0 ∧ B x y h 2 = 0)) ∧
 momentum E B ≠ 0 := by sorry
end OMA.S_mo_179701
