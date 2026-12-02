import OMAStatements.S_mo_207157
import Mathlib

theorem OMA.W242.mix {n : ℕ} (s : Finset (OMA.S_mo_207157.E n)) :
    OMA.S_mo_207157.vertexMixtures s = convexHull ℝ (s : Set (OMA.S_mo_207157.E n)) := by
  ext y
  rw [Finset.mem_convexHull']
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_207157.main := by
  constructor
  · intro n s hs x
    unfold OMA.S_mo_207157.fromVertices
    rw [OMA.W242.mix]
    have hc : IsClosed (convexHull ℝ (s : Set (OMA.S_mo_207157.E n))) :=
      (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    have hne : (convexHull ℝ (s : Set (OMA.S_mo_207157.E n))).Nonempty :=
      (convexHull_nonempty_iff (𝕜 := ℝ)).2 (by simpa using hs)
    rw [hc.mem_iff_infDist_zero hne]
    have := Metric.infDist_nonneg (x := x) (s := convexHull ℝ (s : Set (OMA.S_mo_207157.E n)))
    constructor
    · intro h; linarith
    · intro h; linarith
  · intro n m a b x
    unfold OMA.S_mo_207157.fromHalfspaces
    have h0 : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ max 0 (a i x - b i) :=
      fun i _ => le_max_left _ _
    constructor
    · intro h i
      have h1 : ∑ i : Fin m, max 0 (a i x - b i) = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg h0)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h1 i (Finset.mem_univ i)
      have h3 := le_max_right 0 (a i x - b i)
      linarith
    · intro h
      have : ∑ i : Fin m, max 0 (a i x - b i) = 0 :=
        Finset.sum_eq_zero fun i _ => max_eq_left (by linarith [h i])
      linarith
