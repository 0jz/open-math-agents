import OMAStatements.S_mo_405000
import Mathlib

lemma OMA.aux405000_P : OMA.S_mo_405000.ClosedInf OMA.S_mo_405000.P := by
  intro f hf
  have hne : (⋂ n, (f n).1).Nonempty := by
    by_cases h : ∀ n, true ∈ (f n).1
    · exact ⟨true, Set.mem_iInter.mpr h⟩
    · push_neg at h
      obtain ⟨N, hN⟩ := h
      refine ⟨false, Set.mem_iInter.mpr fun n => ?_⟩
      have hNf : false ∈ (f N).1 := by
        obtain ⟨b, hb⟩ := (f N).2
        cases b
        · exact hb
        · exact absurd hb hN
      rcases le_total n N with hle | hle
      · have hsub : (f N).1 ⊆ (f n).1 := hf hle
        exact hsub hNf
      · obtain ⟨b, hb⟩ := (f n).2
        cases b
        · exact hb
        · have hsub : (f n).1 ⊆ (f N).1 := hf hle
          exact absurd (hsub hb) hN
  refine ⟨⟨⋂ n, (f n).1, hne⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    show (⋂ n, (f n).1) ⊆ (f n).1
    exact Set.iInter_subset _ n
  · intro q hq
    show q.1 ⊆ ⋂ n, (f n).1
    refine Set.subset_iInter fun n => ?_
    have hle : q ≤ f n := hq (Set.mem_range_self n)
    exact hle

lemma OMA.aux405000_atoms {X : Type} (s : Set X) :
    OMA.S_mo_405000.ClosedInf (OMA.S_mo_405000.Atoms s) := by
  intro f hf
  have hconst : ∀ n, f n = f 0 := by
    intro n
    have hle : (f n).1 ⊆ (f 0).1 := hf (Nat.zero_le n)
    obtain ⟨x, -, hx⟩ := (f n).2
    obtain ⟨y, -, hy⟩ := (f 0).2
    apply Subtype.ext
    rw [hx, hy] at hle
    rw [hx, hy]
    have hxy : x = y := by simpa using hle
    rw [hxy]
  refine ⟨f 0, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (hconst n).ge
  · intro q hq
    exact hq (Set.mem_range_self 0)

theorem OMA.solution : type_of% @OMA.S_mo_405000.main := by
  refine ⟨OMA.aux405000_P, OMA.aux405000_atoms _, ?_, ?_, ?_, ?_, ?_⟩
  · intro I p
    exact ⟨fun i => (p i).2.some, fun i => (p i).2.some_mem⟩
  · intro n s t hst
    have hsurj : Function.Surjective (OMA.S_mo_405000.pref n) := by
      intro a
      refine ⟨⟨fun k => if h : k < n then a ⟨k, h⟩ else false, n,
        fun k hk => dif_neg (not_lt.mpr hk)⟩, ?_⟩
      funext i
      simp [OMA.S_mo_405000.pref]
    exact Set.preimage_injective.mpr hsurj hst
  · intro m n h s
    rfl
  · intro n a c
    refine ⟨OMA.aux405000_atoms c, fun t ht htc => ?_⟩
    obtain ⟨x, hx⟩ := ht
    exact ⟨⟨{x}, x, htc hx, rfl⟩, Set.singleton_subset_iff.mpr hx⟩
  · rintro ⟨F, hinj, hF⟩
    have h1 : ({fun _ => true} : Set (ℕ → Bool)) =
        ⨅ n : ℕ, (fun (x : ℕ → Bool) (i : Fin n) => x i) ⁻¹' {fun _ => true} := by
      ext x
      simp only [Set.mem_singleton_iff, Set.iInf_eq_iInter, Set.mem_iInter, Set.mem_preimage]
      constructor
      · rintro rfl n
        rfl
      · intro h
        funext k
        exact congrFun (h (k + 1)) ⟨k, Nat.lt_succ_self k⟩
    have h2 : F {fun _ => true} = ∅ := by
      rw [h1, map_iInf]
      ext y
      simp only [hF, Set.iInf_eq_iInter, Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro h
      obtain ⟨N, hN⟩ := y.2
      have h3 : OMA.S_mo_405000.pref (N + 1) y = fun _ => true := h (N + 1)
      have h4 : y.1 N = true := congrFun h3 ⟨N, Nat.lt_succ_self N⟩
      rw [hN N le_rfl] at h4
      exact Bool.false_ne_true h4
    have h6 : F (⊥ : Set (ℕ → Bool)) = (⊥ : Set OMA.S_mo_405000.EZ) := map_bot F
    exact Set.singleton_ne_empty _ (hinj (h2.trans h6.symm))
