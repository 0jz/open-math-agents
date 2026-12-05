import Mathlib

/-!
# Gagliardo-Nirenberg inequality with a BMO term

Source: https://mathoverflow.net/questions/259014
Credit: @bufoproover

This formalizes the simultaneous approximation question at the end of the
post, rather than the opening inequality. Let `N ≥ 2` and let `p` be real
with `1 < p < ∞`. Given `u ∈ BMO(ℝ^N)` whose distributional Hessian is in
`L^p(ℝ^N)`, can one find a single sequence `vₙ ∈ C_c^∞(ℝ^N)` such that
`|u - vₙ|_BMO → 0` and `‖∇²u - ∇²vₙ‖_{L^p} → 0` as `n → ∞`?
The sequence need not be given by the cutoff construction discussed in the
post, and `u` need not belong to `W^{2,p}(ℝ^N)`.

The unqualified `BMO(ℝ^N)` is read as scalar-valued, so the Hessian has
`N × N` entries, each indexed from `0` to `N - 1`. BMO means local
integrability and finite supremum of mean oscillation over all open
axis-parallel cubes of positive side length. The mean oscillation is the
average absolute deviation from the cube average. All averages, integrals,
and `L^p` norms use Lebesgue measure, with the Frobenius norm on Hessian
values. The distributional Hessian is specified by testing each entry
against every real-valued smooth compactly supported function. For smooth
approximants the classical Hessian is used. The sequence is indexed by
`ℕ`; including a term at zero does not affect either limit.
-/

namespace OMA.S_mo_259014

open MeasureTheory
open scoped ContDiff Topology

abbrev Rn (N : ℕ) := EuclideanSpace ℝ (Fin N)

abbrev HessianValues (N : ℕ) := EuclideanSpace ℝ (Fin N × Fin N)

noncomputable def bmoSeminorm {N : ℕ} (u : Rn N → ℝ) : ENNReal :=
  ⨆ a : Rn N, ⨆ r : {r : ℝ // 0 < r},
    let μ := (volume : Measure (Rn N)).restrict
      {x | ∀ i : Fin N, |x.ofLp i - a.ofLp i| < r.val}
    ENNReal.ofReal (average μ (fun x => |u x - average μ u|))

noncomputable def coordDeriv {N : ℕ} (i : Fin N) (f : Rn N → ℝ) (x : Rn N) : ℝ :=
  lineDeriv ℝ f x (EuclideanSpace.basisFun (Fin N) ℝ i)

noncomputable def classicalHessian {N : ℕ} (f : Rn N → ℝ) (x : Rn N) :
    HessianValues N :=
  WithLp.toLp 2 (fun ij : Fin N × Fin N => coordDeriv ij.1 (coordDeriv ij.2 f) x)

def IsWeakHessian {N : ℕ} (u : Rn N → ℝ) (H : Rn N → HessianValues N) : Prop :=
  ∀ (i j : Fin N) (φ : Rn N → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, (H x).ofLp (i, j) * φ x ∂volume) =
      (∫ x, u x * coordDeriv j (coordDeriv i φ) x ∂volume)

theorem main :
    ∀ (N : ℕ), 2 ≤ N → ∀ (p : ℝ), 1 < p →
      ∀ (u : Rn N → ℝ) (H : Rn N → HessianValues N),
        LocallyIntegrable u volume → bmoSeminorm u < ⊤ →
        MemLp H (ENNReal.ofReal p) volume → IsWeakHessian u H →
        ∃ v : ℕ → Rn N → ℝ,
          (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n)) ∧
          Filter.Tendsto (fun n => bmoSeminorm (fun x => u x - v n x))
            Filter.atTop (𝓝 0) ∧
          Filter.Tendsto
            (fun n => eLpNorm (fun x => H x - classicalHessian (v n) x)
              (ENNReal.ofReal p) volume)
            Filter.atTop (𝓝 0) := by
  sorry

end OMA.S_mo_259014
