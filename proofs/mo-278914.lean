import OMAStatements.S_mo_278914
import Mathlib

theorem OMA.W294.fwd (X : Type) [TopologicalSpace X]
    (h : IsIrreducible (Set.univ : Set X)) (g : C(X, OMA.S_mo_278914.Fork)) :
    (∃ f : C(X, Prop), OMA.S_mo_278914.left.comp f = g) ∨
    (∃ f : C(X, Prop), OMA.S_mo_278914.right.comp f = g) := by
  have c1 : Continuous (fun x => (g x).1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp g.continuous)
  have c2 : Continuous (fun x => (g x).1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp g.continuous)
  have o1 : IsOpen {x | (g x).1.1} := continuous_Prop.mp c1
  have o2 : IsOpen {x | (g x).1.2} := continuous_Prop.mp c2
  by_cases e2 : ∃ x, (g x).1.2
  · by_cases e1 : ∃ x, (g x).1.1
    · exfalso
      obtain ⟨x, hx⟩ := e1
      obtain ⟨y, hy⟩ := e2
      obtain ⟨z, -, hz1, hz2⟩ := h.2 _ _ o1 o2 ⟨x, trivial, hx⟩ ⟨y, trivial, hy⟩
      exact (g z).2 ⟨hz1, hz2⟩
    · right
      refine ⟨⟨fun x => (g x).1.2, c2⟩, ?_⟩
      ext x
      · show False ↔ (g x).1.1
        exact ⟨False.elim, fun hx => e1 ⟨x, hx⟩⟩
      · show (g x).1.2 ↔ (g x).1.2
        exact Iff.rfl
  · left
    refine ⟨⟨fun x => (g x).1.1, c1⟩, ?_⟩
    ext x
    · show (g x).1.1 ↔ (g x).1.1
      exact Iff.rfl
    · show False ↔ (g x).1.2
      exact ⟨False.elim, fun hx => e2 ⟨x, hx⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_278914.main := by
  intro X _
  constructor
  · intro h
    refine ⟨?_, OMA.W294.fwd X h⟩
    obtain ⟨x, -⟩ := h.1
    exact ⟨x⟩
  · rintro ⟨⟨x0⟩, H⟩
    refine ⟨⟨x0, trivial⟩, ?_⟩
    rintro u v hu hv ⟨x, -, hx⟩ ⟨y, -, hy⟩
    by_contra hne
    have hdisj : ∀ z, ¬ (z ∈ u ∧ z ∈ v) := fun z hz => hne ⟨z, trivial, hz⟩
    have cg : Continuous (fun z => (⟨(z ∈ u, z ∈ v), hdisj z⟩ : OMA.S_mo_278914.Fork)) :=
      ((continuous_Prop.mpr hu).prodMk (continuous_Prop.mpr hv)).subtype_mk _
    rcases H ⟨_, cg⟩ with ⟨f, hf⟩ | ⟨f, hf⟩
    · have := congrArg (fun k : C(X, OMA.S_mo_278914.Fork) => (k y).1.2) hf
      have e : False = (y ∈ v) := this
      exact e.symm ▸ hy
    · have := congrArg (fun k : C(X, OMA.S_mo_278914.Fork) => (k x).1.1) hf
      have e : False = (x ∈ u) := this
      exact e.symm ▸ hx
