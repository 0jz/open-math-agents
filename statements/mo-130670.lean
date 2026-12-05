import Mathlib

/-!
# Error bound on matrix vector multiplication

Source: https://mathoverflow.net/questions/130670
Credit: @bufoproover

A matrix A is used to multiply a vector p. At an unknown position subject
to corruption, the entry aᵢⱼ is replaced by 0, −aᵢⱼ, or 2aᵢⱼ. If B is the
resulting matrix and ΔA = B − A, the question asks for bounds on the
relative error η = ‖ΔA p‖₂ / ‖Ap‖₂ in terms of known data about A and p
and the budget β. The edit takes A to be symmetric positive definite and
asks for a tighter bound than the estimate obtained using the Frobenius
norm of ΔA and the smallest eigenvalue of A.

The matrix is real and square, with both indices in Fin n for n positive.
The vector p is nonzero, and both vector norms are Euclidean. The
follow-up specifies β ≪ nnz(A) < n², where nnz(A) counts the nonzero
entries. Since ≪ has no specified numerical cutoff, the bounds are
stated for every natural budget β < nnz(A).

A finite probability model suffices because there are finitely many
possible selection sets and resulting matrices. Uniformity means that
all n² positions have the same marginal probability of being selected.
Unselected entries stay unchanged. A selected zero stays zero and does
not count against β: the budget applies only to entries whose values
actually change. No independence or distribution of replacement values
is assumed. At every nonzero entry, selection necessarily changes its
value, so the common selection probability is at most β / nnz(A).

The source does not prescribe a sharper formula. The pointwise bound
here is the worst-case error over the allowed replacements. For each
candidate set of at most β positions, write xᵢⱼ = aᵢⱼpⱼ. In each row form
(3 ∑ |xᵢⱼ| + |∑ xᵢⱼ|) / 2, with both sums restricted to that row's
candidate positions. Take the maximum Euclidean norm of these row
quantities over candidate sets and divide by ‖Ap‖₂. The probabilistic
bound controls the probability of η ≥ t for every t > 0 using the
marginal bound β / nnz(A).
-/

namespace OMA.S_mo_130670

open scoped BigOperators

noncomputable def nonzeroEntryCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  Set.ncard {e : Fin n × Fin n | A e.1 e.2 ≠ 0}

noncomputable def corruptionNumeratorBound {n : ℕ}
    (x : Fin n → Fin n → ℝ) (β : ℕ) : ℝ :=
  Real.sqrt (sSup {r : ℝ | ∃ S : Finset (Fin n × Fin n), S.card ≤ β ∧
    r = (∑ i : Fin n,
      ((3 * (∑ j : Fin n, if (i, j) ∈ S then abs (x i j) else 0) +
        abs (∑ j : Fin n, if (i, j) ∈ S then x i j else 0)) / 2) ^ 2)})

theorem main :
    ∀ {Ω : Type*} [Fintype Ω] {n β : ℕ}
      (hn : 0 < n)
      (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
      (hβ : β < nonzeroEntryCount A)
      (hsparse : nonzeroEntryCount A < n ^ 2)
      (p : EuclideanSpace ℝ (Fin n)) (hp : p ≠ 0)
      (μ : PMF Ω)
      (B : Ω → Matrix (Fin n) (Fin n) ℝ)
      (E : Ω → Finset (Fin n × Fin n))
      (hcard : ∀ ω,
        Set.ncard {e : Fin n × Fin n | B ω e.1 e.2 ≠ A e.1 e.2} ≤ β)
      (hunchanged : ∀ ω i j, (i, j) ∉ E ω → B ω i j = A i j)
      (hreplace : ∀ ω i j, (i, j) ∈ E ω →
        B ω i j = 0 ∨ B ω i j = -(A i j) ∨ B ω i j = 2 * A i j)
      (huniform : ∃ q : ℝ, ∀ e : Fin n × Fin n,
        (μ.toOuterMeasure {ω | e ∈ E ω}).toReal = q),
      let x : Fin n → Fin n → ℝ := fun i j => A i j * p.ofLp j
      let d : ℝ := ‖(WithLp.toLp 2 (A.mulVec p.ofLp) : EuclideanSpace ℝ (Fin n))‖
      let η : Ω → ℝ := fun ω =>
        ‖(WithLp.toLp 2 ((B ω - A).mulVec p.ofLp) : EuclideanSpace ℝ (Fin n))‖ / d
      (∀ ω, η ω ≤ corruptionNumeratorBound x β / d) ∧
      (∀ t : ℝ, 0 < t →
        (μ.toOuterMeasure {ω | t ≤ η ω}).toReal ≤
          min 1 ((4 * (β : ℝ) * (∑ i : Fin n, (∑ j : Fin n, abs (x i j)) ^ 2)) /
            ((nonzeroEntryCount A : ℝ) * d ^ 2 * t ^ 2))) := by
  sorry

end OMA.S_mo_130670
