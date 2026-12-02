import Mathlib

/-!
# Moments of matrix multiplied with diagonal matrix with Gaussians

Source: https://mathoverflow.net/questions/147419
Credit: @bufoproover

Let `T` be a circulant Toeplitz matrix and let `D` be a diagonal matrix
whose diagonal entries are independent, identically distributed, centered
circular complex Gaussians. How can one compute `E[(Dᴴ T D)^n]`,
preferably by a formula in the spectrum of `T` rather than a direct Wick
expansion?

The matrices have positive size `d`, with rows and columns indexed by
`ZMod d`. The first column `t` gives `T i j = t (i - j)`. The common
variance is `v = E[|D j j|²]`: the real and imaginary parts are independent
real Gaussians with mean zero and variance `v / 2`. We allow `v = 0`,
giving the point mass at zero. The superscript `ᴴ` denotes conjugate
transpose, the expectation is entrywise, and `n` ranges over the natural
numbers, with the zeroth matrix power equal to the identity.

The formula uses the eigenvalues indexed by Fourier mode, namely the
discrete Fourier transform of `t`, not an unordered spectrum. It gives
zero off the diagonal and the same value at every diagonal entry.
That value is `v^n` times a sum over all length-`n` closed walks based at
zero, with loops and repeated vertices allowed. Each step from `a` to
`b` contributes the inverse Fourier transform of the eigenvalues at
`a - b`. The product of these step factors is multiplied by the product
over vertices of the factorials of their departure counts. The final
vertex of a walk is not counted as a departure. For `n = 0` there is one
walk and the step product is empty.
-/

namespace OMA.S_mo_147419

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def gaussianPairLaw (d : ℕ) [NeZero d] (v : NNReal) :
    Measure (ZMod d → ℝ × ℝ) :=
  let μ := gaussianReal 0 (v / 2)
  Measure.pi (fun _ : ZMod d => μ.prod μ)

def gaussianDiagonal {d : ℕ} (x : ZMod d → ℝ × ℝ) :
    Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.diagonal (fun j => (⟨(x j).1, (x j).2⟩ : ℂ))

def departureCount {d n : ℕ} (w : Fin (n + 1) → ZMod d) (j : ZMod d) : ℕ :=
  (Finset.univ.filter (fun r : Fin n => w r.castSucc = j)).card

noncomputable def spectralMoment {d : ℕ} [NeZero d] (v : NNReal) (n : ℕ)
    (eig : ZMod d → ℂ) : ℂ :=
  let a : ZMod d → ℂ := (ZMod.dft (N := d) (E := ℂ)).symm eig
  let walks : Finset (Fin (n + 1) → ZMod d) :=
    Finset.univ.filter (fun w => w 0 = 0 ∧ w (Fin.last n) = 0)
  (Complex.ofReal (v : ℝ)) ^ n *
    walks.sum (fun w =>
      (∏ r : Fin n, a (w r.castSucc - w r.succ)) *
        (∏ j : ZMod d, (Nat.factorial (departureCount (n := n) w j) : ℂ)))

theorem main :
    ∀ (d : ℕ) [NeZero d] (t : ZMod d → ℂ) (v : NNReal) (n : ℕ)
        (i j : ZMod d),
      (∫ x : ZMod d → ℝ × ℝ,
        (let D := gaussianDiagonal (d := d) x
         ((D.conjTranspose * Matrix.circulant t * D) ^ n) i j)
          ∂(gaussianPairLaw d v)) =
        if i = j then spectralMoment v n (ZMod.dft (N := d) (E := ℂ) t) else 0 := by
  sorry

end OMA.S_mo_147419
