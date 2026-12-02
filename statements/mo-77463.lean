import Mathlib
/-! # Generalized Fourier transform and convolution?
https://mathoverflow.net/questions/77463 -/
namespace OMA.S_mo_77463

variable {n : ℕ} [NeZero n]

noncomputable def ft (a : ZMod n → ℂ) (χ : AddChar (ZMod n) ℂ) : ℂ :=
  ∑ x, a x * χ x

noncomputable def ft₂ (c : ZMod n → ZMod n → ℂ) (χ ψ : AddChar (ZMod n) ℂ) : ℂ :=
  ∑ x, ∑ y, c x y * χ x * ψ y

theorem main : ∀ (n r s : ℕ) [NeZero n] [NeZero r] [NeZero s]
    (a : Fin r → ZMod n → ℂ) (b : Fin s → ZMod n → ℂ),
    (∀ (ij : Fin r × Fin s) (χ ψ : AddChar (ZMod n) ℂ),
      ft₂ (fun x y => a ij.1 x * b ij.2 y) χ ψ = ft (a ij.1) χ * ft (b ij.2) ψ) ∧
    (∀ (ij : Fin r × Fin s) (χ : AddChar (ZMod n) ℂ),
      ft (fun t => ∑ x, a ij.1 x * b ij.2 (t-x)) χ = ft (a ij.1) χ * ft (b ij.2) χ) := by sorry
end OMA.S_mo_77463
