import Mathlib

/-!
# Interpolation between $H^1$ and $H^1\cap L^1$

Source: https://mathoverflow.net/questions/228946
Credit: @bufoproover

Capublanca asks how to bound $M_p$ in terms of $M_1$ and the operator norm
of a bounded real-linear functional $T:H^1(\mathbb R^3)\to\mathbb R$.
Write $N=\|T\|$ for the operator norm, which the source also calls $M_2$.
For each real $p\in[1,2]$, $M_p$ is the least constant such that
$|Tf|\le M_p(\|f\|_{H^1}+\|f\|_{L^p})$ for all
$f\in H^1(\mathbb R^3)\cap L^p(\mathbb R^3)$. In particular, the
sum-norm constant at $p=2$ is distinct in definition from $N$.

Here $H^1$ is the real Sobolev space $W^{1,2}$, with norm
$(\|f\|_2^2+\sum_{i=0}^2\|\partial_i f\|_2^2)^{1/2}$. All Lebesgue
spaces use Lebesgue measure and identify functions almost everywhere.
In the graph of the weak derivatives, slot zero stores the function
and slot $i+1$ stores its weak derivative in coordinate $i$, for
$i=0,1,2$. The identities
$\int f\,\partial_i\varphi+\int(\partial_i f)\varphi=0$
are imposed for all smooth compactly supported real test functions.
Each $M_p$ is the supremum of the ratios of $|Tf|$ to
$\|f\|_{H^1}+\|f\|_{L^p}$ over nonzero members of the intersection.

Under the source hypothesis $M_1<N$, the question is formulated as a
sharp universal bound: for a fixed $p$ and a fixed realized pair
$(M_1,N)$, take the least upper bound over all functionals with exactly
that pair. The sharp-bound statement is that this least upper bound is
$M_1$ at $p=1$ and $N$ for every $1<p\le 2$. The least upper bound
need not be attained by a single functional.
-/

namespace OMA.S_mo_228946

open MeasureTheory
open scoped Classical

abbrev R3 := EuclideanSpace ℝ (Fin 3)

abbrev H1Data := PiLp 2 (fun _ : Fin 4 => Lp ℝ 2 (volume : Measure R3))

noncomputable def h1Submodule : Submodule ℝ H1Data :=
  ⨅ (i : Fin 3) (φ : TestFunction (⊤ : TopologicalSpace.Opens R3) ℝ ⊤),
    let dφ : R3 → ℝ := fun x => fderiv ℝ φ.toFun x (EuclideanSpace.single i 1)
    ⨅ (hφ : MemLp φ.toFun 2 volume) (hdφ : MemLp dφ 2 volume),
      let test : H1Data := WithLp.toLp 2 (fun j : Fin 4 =>
        if j = 0 then hφ.toLp φ.toFun |> fun _ => hdφ.toLp dφ
        else if j = i.succ then hφ.toLp φ.toFun else 0)
      (innerSL ℝ test).toLinearMap.ker

noncomputable def optimalConstant (T : ↥h1Submodule →L[ℝ] ℝ) (p : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f : ↥h1Submodule,
    let u : R3 → ℝ := ⇑(WithLp.ofLp f.val 0)
    f ≠ 0 ∧ MemLp u (ENNReal.ofReal p) volume ∧
      r = |T f| / (‖f‖ + (eLpNorm u (ENNReal.ofReal p) volume).toReal)}

theorem main :
    ∀ T : ↥h1Submodule →L[ℝ] ℝ, optimalConstant T 1 < ‖T‖ →
      ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
        IsLUB
          {r : ℝ | ∃ S : ↥h1Submodule →L[ℝ] ℝ,
            optimalConstant S 1 = optimalConstant T 1 ∧
            ‖S‖ = ‖T‖ ∧ r = optimalConstant S p}
          (if p = 1 then optimalConstant T 1 else ‖T‖) := by
  sorry

end OMA.S_mo_228946
