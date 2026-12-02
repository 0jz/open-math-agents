import OMAStatements.S_mo_93192

open Filter Set OMA.S_mo_93192
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_93192.main := by
  have key : ∀ (k : ℕ) (E ι : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      (U : Set E) (f : E → ι → ℝ),
      Bastiani k U f ↔ ∀ i, Bastiani k U (fun x => f x i) := by
    intro k
    induction k with
    | zero =>
      intro E ι _ _ _ U f
      simp only [Bastiani]
      exact continuousOn_pi
    | succ k ih =>
      intro E ι _ _ _ U f
      simp only [Bastiani]
      constructor
      · rintro ⟨hc, df, hd, hb⟩ i
        refine ⟨continuousOn_pi.1 hc i, fun p => df p i, ?_,
          (ih (E × E) ι (Prod.fst ⁻¹' U) df).1 hb i⟩
        intro x hx v
        exact tendsto_pi_nhds.1 (hd x hx v) i
      · intro h
        choose hc dfi hd hb using h
        refine ⟨continuousOn_pi.2 hc, fun p i => dfi i p, ?_,
          (ih (E × E) ι (Prod.fst ⁻¹' U) _).2 hb⟩
        intro x hx v
        exact tendsto_pi_nhds.2 (fun i => hd i x hx v)
  intro E ι _ _ _ _ _ _ U _ f
  constructor
  · intro h i k
    exact (key k E ι U f).1 (h k) i
  · intro h k
    exact (key k E ι U f).2 (fun i => h i k)
