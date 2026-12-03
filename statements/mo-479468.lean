import Mathlib

/-! # Second variation formula in Spivak, Volume 4
https://mathoverflow.net/questions/479468

Necessary Euclidean-line case of the proposed universal formula. In the standard
metric the inner product is multiplication and the pullback covariant derivatives
are ordinary parameter derivatives. The variation is given by a smooth extension
on a neighborhood of the parameter rectangle.
-/
namespace OMA.S_mo_479468

noncomputable def T (a : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ := deriv (a s) t
noncomputable def V (a : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ := deriv (fun r => a r t) s
noncomputable def energy (a : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (T a s t)^2 / 2
noncomputable def flux (a : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  V a 0 t * deriv (fun s => T a s t) 0

theorem main : ∀ (ε : ℝ) (a : ℝ → ℝ → ℝ), 0 < ε →
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => a p.1 p.2) →
    (∀ s ∈ Set.Ioo (-ε) ε, ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (T a s) t = 0) →
    deriv (deriv (energy a)) 0 = -(flux a 1 - flux a 0) := by sorry

end OMA.S_mo_479468
