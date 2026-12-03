import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# A plane ray which limits onto itself

Source: https://mathoverflow.net/questions/418244

A plane ray is the range of a continuous injective map from the nonnegative real half-line to
the real plane. It limits onto itself if every point of the range is the limit of images of a
sequence of parameters tending to infinity. The question asks whether every such range is
indecomposable. The closedness of the two pieces in a decomposition is relative to the range.
-/

namespace OMA.S_mo_418244

open Set Filter Topology

/-- Every self-limiting plane ray is indecomposable. -/
theorem main :
    ∀ f : Ici (0 : ℝ) → ℝ × ℝ, Continuous f → Function.Injective f →
      (∀ x ∈ range f, ∃ a : ℕ → Ici (0 : ℝ),
        Tendsto (fun n => (a n : ℝ)) atTop atTop ∧ Tendsto (f ∘ a) atTop (𝓝 x)) →
      ¬ ∃ A B : Set (range f),
        IsClosed A ∧ IsConnected A ∧ A ≠ univ ∧
        IsClosed B ∧ IsConnected B ∧ B ≠ univ ∧ A ∪ B = univ := by
  sorry

end OMA.S_mo_418244
