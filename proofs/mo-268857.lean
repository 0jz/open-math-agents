import OMAStatements.S_mo_268857
import Mathlib

namespace OMA.S_mo_268857

theorem aux_exp (X : Type*) [TopologicalSpace X] [IrreducibleSpace X] :
    HausdorffExponentials X := by
  intro Y _ _
  refine ⟨⟨Prod.fst, continuous_fst⟩, ?_⟩
  intro Z _ f
  obtain ⟨x0⟩ := (IrreducibleSpace.toNonempty : Nonempty X)
  have hconst : ∀ z x, f (z, x) = f (z, x0) := by
    intro z x
    have hpre : IsPreirreducible ((fun x : X => f (z, x)) '' Set.univ) :=
      (PreirreducibleSpace.isPreirreducible_univ).image _
        (by fun_prop : Continuous fun x : X => f (z, x)).continuousOn
    exact hpre.subsingleton ⟨x, Set.mem_univ _, rfl⟩ ⟨x0, Set.mem_univ _, rfl⟩
  refine ⟨⟨fun z => f (z, x0), by fun_prop⟩, ?_, ?_⟩
  · intro z x
    exact (hconst z x).symm
  · intro g hg
    ext z
    exact hg z x0

theorem irr : @IrreducibleSpace ℝ (cocountable ℝ) := by
  letI := cocountable ℝ
  refine @IrreducibleSpace.mk _ _ ⟨?_⟩ ⟨0⟩
  intro u v hu hv hx hy
  obtain ⟨x, _, hx⟩ := hx
  obtain ⟨y, _, hy⟩ := hy
  have hu2 : u = ∅ ∨ uᶜ.Countable := hu
  have hv2 : v = ∅ ∨ vᶜ.Countable := hv
  have hu3 : uᶜ.Countable := hu2.resolve_left (fun h => by simp [h] at hx)
  have hv3 : vᶜ.Countable := hv2.resolve_left (fun h => by simp [h] at hy)
  by_contra hne
  have hsub : (Set.univ : Set ℝ) ⊆ uᶜ ∪ vᶜ := by
    intro z _
    by_contra hz
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hz
    exact hne ⟨z, Set.mem_univ _, hz⟩
  exact Cardinal.not_countable_real ((hu3.union hv3).mono hsub)

theorem not_cc : ¬ @CoreCompact ℝ (cocountable ℝ) := by
  letI := cocountable ℝ
  intro h
  obtain ⟨V, hVo, h0, hV⟩ := h Set.univ isOpen_univ 0 (Set.mem_univ _)
  have hV2 : V = ∅ ∨ Vᶜ.Countable := hVo
  have hVc : Vᶜ.Countable := hV2.resolve_left (fun h => by simp [h] at h0)
  have hVinf : V.Infinite := by
    intro hfin
    apply Cardinal.not_countable_real
    have h1 : (Set.univ : Set ℝ) = V ∪ Vᶜ := (Set.union_compl_self V).symm
    rw [h1]
    exact hfin.countable.union hVc
  have e : ℕ ↪ V := Set.Infinite.natEmbedding V hVinf
  let W : ℕ → Set ℝ := fun n => {x | ∀ k, n ≤ k → x ≠ (e k : ℝ)}
  have hdir : Directed (· ⊆ ·) W := by
    intro a b
    exact ⟨max a b, fun x hx k hk => hx k (le_trans (le_max_left _ _) hk),
      fun x hx k hk => hx k (le_trans (le_max_right _ _) hk)⟩
  have hopen : ∀ n, IsOpen (W n) := by
    intro n
    have h3 : (W n)ᶜ.Countable := by
      refine (Set.countable_range (fun k : ℕ => (e k : ℝ))).mono ?_
      intro x hx
      simp only [W, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hx
      obtain ⟨k, _, hk⟩ := hx
      exact ⟨k, (not_not.mp hk).symm⟩
    exact Or.inr h3
  have hcover : (Set.univ : Set ℝ) ⊆ ⋃ n, W n := by
    intro x _
    rw [Set.mem_iUnion]
    by_cases hx : ∃ k, x = (e k : ℝ)
    · obtain ⟨k, rfl⟩ := hx
      refine ⟨k + 1, fun j hj hEq => ?_⟩
      have hkj : k = j := e.injective (Subtype.ext hEq)
      omega
    · exact ⟨0, fun k _ hk => hx ⟨k, hk⟩⟩
  obtain ⟨n, hn⟩ := hV ℕ W hdir hopen hcover
  exact hn (e n).2 n le_rfl rfl

end OMA.S_mo_268857

theorem OMA.solution : type_of% @OMA.S_mo_268857.main := by
  refine ⟨fun X _ _ => OMA.S_mo_268857.aux_exp X, ?_, OMA.S_mo_268857.not_cc⟩
  exact @OMA.S_mo_268857.aux_exp ℝ (OMA.S_mo_268857.cocountable ℝ) OMA.S_mo_268857.irr
