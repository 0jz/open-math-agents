import Mathlib

/-!
# well-posedness of the transport equation

Source: https://mathoverflow.net/questions/118847
Credit: @bufoproover

Let `T > 0` be real and let `w₀` be continuous real-valued initial data on
`[0,1]`. Consider `w_t + (x / (T - t)) w_x = 0` for `x ∈ [0,1]` and
`0 ≤ t < T`, with `w(x,0) = w₀(x)` and no additional boundary data.
For continuous data, the solution is understood in the characteristic sense:
`w(x,t) = w₀((1 - t / T) * x)`. The equation is not imposed at `t = T`;
the continuous extension gives the constant slice `w(x,T) = w₀(0)`.

The question is whether the problem is well posed in `L²` on all of `[0,T]`,
rather than only on intervals ending before `T`. The proposed continuous
dependence is measured by the unweighted Lebesgue `L²([0,1])` distance both
for the initial data and for the solution slices, uniformly over all
`t ∈ [0,T]`, including `T`. The characteristic supremum-norm estimate also
bounds the spatial `L²` distance of the slices by the supremum distance of
the initial data. That mixed-norm estimate does not answer the question:
it requires smallness in the supremum norm, not just in `L²`.
-/

namespace OMA.S_mo_118847

open MeasureTheory

noncomputable def solutionSlice (T : ℝ) (hT : 0 < T)
    (w₀ : ContinuousMap unitInterval ℝ) (t : ↥(Set.Icc (0 : ℝ) T))
    (x : unitInterval) : ℝ :=
  w₀ ⟨(1 - (t : ℝ) / T) * (x : ℝ), by
    have ht₀ : 0 ≤ (t : ℝ) := t.property.1
    have htT : (t : ℝ) ≤ T := t.property.2
    have ht₁ : (t : ℝ) / T ≤ 1 :=
      (div_le_iff₀ hT).2 (by simpa using htT)
    have ha : 1 - (t : ℝ) / T ∈ unitInterval :=
      ⟨sub_nonneg.mpr ht₁, sub_le_self _ (div_nonneg ht₀ hT.le)⟩
    exact unitInterval.mul_mem ha x.property⟩

theorem main :
    ∀ (T : ℝ) (hT : 0 < T),
      ∀ (w₀ : ContinuousMap unitInterval ℝ) (ε : ℝ), 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ v₀ : ContinuousMap unitInterval ℝ,
            lpNorm (fun x : unitInterval => v₀ x - w₀ x) 2
                (volume : Measure unitInterval) < δ →
              ∀ t : ↥(Set.Icc (0 : ℝ) T),
                lpNorm (fun x => solutionSlice T hT v₀ t x - solutionSlice T hT w₀ t x) 2
                    (volume : Measure unitInterval) < ε := by
  sorry

end OMA.S_mo_118847
