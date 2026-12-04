import Mathlib

/-!
# Lindeberg exchange with an infinite-variance stable reference

András Salamon asks whether individual summand replacement can give
a stable limit where the reference has infinite variance.
Source: https://mathoverflow.net/questions/55151.

The reference is the standard Cauchy probability law. The comparison
law adds an independent fair sign to a standard Cauchy variable. These
are distinct laws, and neither has a finite second moment. The normalized
sum of n independent reference variables has exactly the reference law.
Replace the n summands one at a time: each exchange adds a fair ±1/n
shift to the corresponding intermediate law. For a bounded real test
function with M-Lipschitz derivative, the accumulated expectation error
is at most M/(2n). The characteristic-function error at frequency t is
at most t²/(2n), and the normalized sums converge weakly to the Cauchy law.

The final assertion gives a more general replacement criterion. Let
the reference characteristic function be exp(−q|t|^α), as for a
symmetric strictly stable law. If the one-summand characteristic
functions differ by at most C|t|^β near zero with β>α>0, then at each
fixed frequency t the normalized sums have error at most
C|t|^β n^(1−β/α) for all sufficiently large n. This implies weak
convergence by Lévy's continuity theorem.

The affirmative answer to the source question has prior literature.
Peng Chen and Lihu Xu give a wider stable Lindeberg theorem, including
asymmetric laws, in J. Math. Anal. Appl. (2019), arXiv:1809.10864.
Here the concrete Cauchy calculation uses Fourier inversion, followed
by a direct proof by individual exchanges for smooth test functions.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction FourierTransform
namespace OMA.S_mo_55151

def reference : ProbabilityMeasure ℝ := ⟨cauchyMeasure 0 1, inferInstance⟩
def signLaw (h : ℝ) : ProbabilityMeasure ℝ :=
  ⟨bernoulliMeasure h (-h) ⟨1/2,by constructor <;> norm_num⟩,inferInstance⟩
def addLaw (a b : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨(a:Measure ℝ) ∗ (b:Measure ℝ),inferInstance⟩
def displaced := addLaw reference (signLaw 1)
def repeated (a : ProbabilityMeasure ℝ) : ℕ → ProbabilityMeasure ℝ
  | 0 => ⟨Measure.dirac 0,inferInstance⟩
  | k+1 => addLaw (repeated a k) a
def scaled (c : ℝ) (a : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  a.map (f := (c * ·)) (by fun_prop)
def mixed (n k : ℕ) := scaled (n:ℝ)⁻¹ (addLaw (repeated reference (n-k)) (repeated displaced k))



def expectation (f : ℝ →ᵇ ℝ) (a : ProbabilityMeasure ℝ) := ∫ x, f x ∂(a : Measure ℝ)



def factor (α : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(-1/α)

def normalized (α : ℝ) (a : ProbabilityMeasure ℝ) (n : ℕ) :=
  scaled (factor α n) (repeated a n)



theorem main :
    (¬ MemLp id 2 (reference : Measure ℝ)) ∧
    (¬ MemLp id 2 (displaced : Measure ℝ)) ∧ displaced ≠ reference ∧
    (∀ n : ℕ, 0 < n → scaled (n:ℝ)⁻¹ (repeated reference n) = reference) ∧
    (∀ n : ℕ, 0 < n → ∀ (f : ℝ →ᵇ ℝ) (d : ℝ → ℝ) (M : ℝ≥0),
      (∀ x, HasDerivAt f (d x) x) → LipschitzWith M d →
      dist (expectation f reference) (expectation f (scaled (n:ℝ)⁻¹ (repeated displaced n))) ≤
        (M:ℝ)/(2*n)) ∧
    (∀ n : ℕ, 0 < n → ∀ t : ℝ, dist (charFun reference t)
      (charFun (scaled (n:ℝ)⁻¹ (repeated displaced n)) t) ≤ (t^2/2)/n) ∧
    Tendsto (fun n : ℕ => scaled (n:ℝ)⁻¹ (repeated displaced n)) atTop (𝓝 reference) ∧
    (∀ (a b : ProbabilityMeasure ℝ) (α β q C : ℝ), 0 < α → α < β →
      (∀ s : ℝ, charFun a s = (Real.exp (-q*|s|^α) : ℝ)) →
      (∀ᶠ s in 𝓝 (0:ℝ), dist (charFun a s) (charFun b s) ≤ C*|s|^β) →
      (∀ t : ℝ, ∀ᶠ n : ℕ in atTop, dist (charFun a t) (charFun (normalized α b n) t) ≤
        (C*|t|^β)*(n:ℝ)^(1-β/α)) ∧ Tendsto (normalized α b) atTop (𝓝 a)) := by
  sorry

end OMA.S_mo_55151
