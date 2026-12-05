import OMAStatements.S_mo_281615

open Set
open scoped unitInterval

namespace OMA.EndpointCorrection

lemma second_eq {V Z : Type} [TopologicalSpace V] [TopologicalSpace Z]
    [TotallyDisconnectedSpace Z] (f : C(I, V × Z)) (t : I) :
    (f t).2 = (f 0).2 := by
  have h : (range (fun u : I => (f u).2)).Subsingleton :=
    (isPreconnected_range (continuous_snd.comp f.continuous)).subsingleton
  exact h (mem_range_self t) (mem_range_self 0)

end OMA.EndpointCorrection

open OMA.S_mo_281615 OMA.EndpointCorrection in
theorem OMA.solution : type_of% @OMA.S_mo_281615.main := by
  intro V Z _ _ _ _
  let e : C(I, V × Z) → range (endpoints (X := V × Z)) :=
    fun g => ⟨endpoints g, mem_range_self g⟩
  change IsOpenMap e
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨f, hf, rfl⟩
  let s : range (endpoints (X := V × Z)) → C(I, V × Z) := fun q =>
    ⟨fun t => ((f t).1 + (1 - (t : ℝ)) • (q.val.1.1 - (f 0).1) +
      (t : ℝ) • (q.val.2.1 - (f 1).1), q.val.1.2), by fun_prop⟩
  have hs : Continuous s := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : range (endpoints (X := V × Z)) × I =>
      ((f p.2).1 + (1 - (p.2 : ℝ)) • (p.1.val.1.1 - (f 0).1) +
        (p.2 : ℝ) • (p.1.val.2.1 - (f 1).1), p.1.val.1.2))
    fun_prop
  have hsf : s (e f) = f := by
    apply ContinuousMap.ext
    intro t
    apply Prod.ext
    · simp [s, e, endpoints]
    · exact (second_eq f t).symm
  have hright (q : range (endpoints (X := V × Z))) : e (s q) = q := by
    have hz : q.val.1.2 = q.val.2.2 := by
      obtain ⟨g, hg⟩ := q.property
      rw [← hg]
      exact (second_eq g 1).symm
    apply Subtype.ext
    change endpoints (s q) = q.val
    unfold endpoints
    apply Prod.ext <;> apply Prod.ext <;> simp [s, hz, add_sub_cancel_left]
  apply Filter.mem_of_superset ((hU.preimage hs).mem_nhds ?_) ?_
  · change s (e f) ∈ U
    rwa [hsf]
  · intro q hq
    exact ⟨s q, hq, hright q⟩