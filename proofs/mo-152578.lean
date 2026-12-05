import OMAStatements.S_mo_152578

lemma OMA.S_mo_152578.edge_between_colors {V : Type} {G : SimpleGraph V} {n : ℕ}
    (c : G.Coloring (Fin n)) (h : (n : ℕ∞) ≤ G.chromaticNumber)
    {i k : Fin n} (hik : i ≠ k) :
    ∃ u v, G.Adj u v ∧ c u = i ∧ c v = k := by
  by_contra hn
  classical
  let f (v : V) : Fin n := if c v = i then k else c v
  have hf {u v : V} (huv : G.Adj u v) : f u ≠ f v := by
    by_cases hu : c u = i <;> by_cases hv : c v = i
    · exact False.elim (c.valid huv (hu.trans hv.symm))
    · intro hEq
      exact hn ⟨u, v, huv, hu, (by simpa [f, hu, hv] using hEq.symm)⟩
    · intro hEq
      exact hn ⟨v, u, huv.symm, hv, (by simpa [f, hu, hv] using hEq)⟩
    · simpa [f, hu, hv] using c.valid huv
  let d : G.Coloring (Fin n) := SimpleGraph.Coloring.mk f hf
  obtain ⟨v, hv⟩ := (SimpleGraph.le_chromaticNumber_iff_forall_surjective.mp h) d i
  change f v = i at hv
  by_cases hvi : c v = i
  · exact hik.symm (by simpa [f, hvi] using hv)
  · exact hvi (by simpa [f, hvi] using hv)

theorem OMA.solution : type_of% @OMA.S_mo_152578.main := by
  intro V G n c e h i j
  constructor
  · rintro ⟨u, v, huv, hu, hv⟩ hij
    exact c.valid huv (hu.trans (e.injective (hij.trans hv.symm)))
  · intro hij
    have hik : i ≠ e.symm j := by
      intro heq
      apply hij
      rw [heq, e.apply_symm_apply]
    obtain ⟨u, v, huv, hu, hv⟩ := OMA.S_mo_152578.edge_between_colors c h hik
    exact ⟨u, v, huv, hu, (congrArg e hv).trans (e.apply_symm_apply j)⟩
