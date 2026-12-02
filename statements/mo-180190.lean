import Mathlib

/-!
# ε-covering number of a set of rank-2 matrices

Source: https://mathoverflow.net/questions/180190
Credit: @bufoproover

Let a ∈ ℝᵐ and b ∈ ℝⁿ be Euclidean unit vectors with m ≤ n, and let Fₘ,ₙ
be the first m rows of the n-point DFT matrix. To bound the tail probability
of a random process, the source asks for an upper bound on the spectral-norm
ε-covering number of
S = {Fₘ,ₙ ⊙ (axᵀ + ybᵀ) : x ∈ ℝⁿ, y ∈ ℝᵐ, ‖axᵀ + ybᵀ‖_F ≤ 1},
where ⊙ is the Hadamard product and ‖·‖_F is the Frobenius norm. The source
obtains (1 + 2/ε)^(m+n−1) by bounding the spectral norm by the Frobenius norm
and reducing to a Euclidean unit ball. Is this upper bound sharp? ([mathoverflow.net](https://mathoverflow.net/questions/180190/epsilon-covering-number-of-a-set-of-rank-2-matrices))

Rows and columns are indexed from zero: 0 ≤ i < m and 0 ≤ j < n. The DFT
entry is exp(−2π𝑖ij/n), with 𝑖 the imaginary unit and no normalization
factor, as in the related question by the same author. ([math.stackexchange.com](https://math.stackexchange.com/questions/854451/spectral-norm-of-a-hadamard-product))
The spectral norm is the operator norm from complex Euclidean n-space to
complex Euclidean m-space. For ε > 0, the covering number is the minimum
number of closed spectral-norm balls of radius ε, centered in S, that cover S.

Sharpness here means sharpness as ε tends to zero for each fixed m, n, a, b:
the covering number is at least a positive constant times the stated upper
bound for all sufficiently small positive ε. The constant and the threshold
may depend on m, n, a, b.
-/

namespace OMA.S_mo_180190

noncomputable def dftRows (m n : ℕ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun (i : Fin m) (j : Fin n) =>
    letI : NeZero n := ⟨ne_of_gt (lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)⟩
    ZMod.stdAddChar (-((i.val : ZMod n) * (j.val : ZMod n)))

open scoped Matrix.Norms.Frobenius in
noncomputable def matrixSet {m n : ℕ}
    (a : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin n)) :
    Set (Matrix (Fin m) (Fin n) ℂ) :=
  {A | ∃ (x : Fin n → ℝ) (y : Fin m → ℝ),
    let X := Matrix.vecMulVec a.ofLp x + Matrix.vecMulVec y b.ofLp
    ‖X‖ ≤ 1 ∧ A = Matrix.hadamard (dftRows m n) (X.map Complex.ofReal)}

open scoped Matrix.Norms.L2Operator

theorem main :
    ∀ (m n : ℕ), m ≤ n →
    ∀ (a : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin n)),
    ‖a‖ = 1 → ‖b‖ = 1 →
    let N := fun ε : ℝ =>
      ENat.toENNReal (Metric.coveringNumber (Real.toNNReal ε) (matrixSet a b))
    let U := fun ε : ℝ => (1 + 2 / ε) ^ (m + n - 1)
    (∀ ε : ℝ, 0 < ε → N ε ≤ ENNReal.ofReal (U ε)) ∧
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ ε : ℝ, 0 < ε → ε < δ → ENNReal.ofReal (c * U ε) ≤ N ε := by
  sorry

end OMA.S_mo_180190
