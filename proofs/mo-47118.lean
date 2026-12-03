import OMAStatements.S_mo_47118
import Mathlib

namespace OMA.W263

noncomputable def G : OMA.S_mo_47118.TopGroupoid ℝ (ℝ × ℝ) where
  src := Prod.fst
  tgt := Prod.fst
  ident := fun x => (x, 0)
  comp := fun g f => (g.1, g.2 + f.2)
  inv := fun f => (f.1, -f.2)
  src_ident := fun _ => rfl
  tgt_ident := fun _ => rfl
  src_comp := fun g f h => h
  tgt_comp := fun g f h => rfl
  ident_comp := fun f => by ext <;> simp
  comp_ident := fun f => by ext <;> simp
  assoc := fun h g f _ _ => by ext <;> simp [add_assoc]
  src_inv := fun _ => rfl
  tgt_inv := fun _ => rfl
  inv_comp := fun f => by ext <;> simp
  comp_inv := fun f => by ext <;> simp
  continuous_src := continuous_fst
  continuous_tgt := continuous_fst
  continuous_ident := by fun_prop
  continuous_inv := by fun_prop
  continuousOn_comp := Continuous.continuousOn (by fun_prop)

noncomputable def N : OMA.S_mo_47118.TDNormalSubgroupoid G where
  carrier := {p | p.1 = 0 ∨ p.2 = 0}
  ident_mem := fun x => Or.inr rfl
  comp_mem := by
    intro m n hm hn h
    simp only [G] at h
    simp only [G, Set.mem_ofPred_eq] at hm hn ⊢
    rcases hm with hm | hm
    · exact Or.inl hm
    · rcases hn with hn | hn
      · exact Or.inl (h.trans hn)
      · right; simp [hm, hn]
  inv_mem := by
    intro n hn
    simp only [G, Set.mem_ofPred_eq] at hn ⊢
    rcases hn with hn | hn
    · exact Or.inl hn
    · right; simp [hn]
  totallyDisconnected := fun _ _ => rfl
  normal := by
    intro g n hn h
    simp only [G] at h
    simp only [G, Set.mem_ofPred_eq] at hn ⊢
    rcases hn with hn | hn
    · exact Or.inl (h.symm.trans hn)
    · right; simp [hn]

noncomputable def F (p : ℝ × ℝ) : ℝ × ℝ := if p.1 = 0 then (0, 0) else p

theorem F_inv (g h : ℝ × ℝ) (r : OMA.S_mo_47118.cosetRel G N g h) : F g = F h := by
  obtain ⟨n, hn, h1, h2⟩ := r
  simp only [G] at h1 h2
  simp only [N, Set.mem_ofPred_eq] at hn
  subst h2
  by_cases hg : g.1 = 0
  · simp [F, hg]
  · have hn2 : n.2 = 0 := by
      rcases hn with hn | hn
      · exact absurd (h1.symm.trans hn) hg
      · exact hn
    simp [hn2]

theorem aux : ∃ (Ob Mor : Type) (_ : TopologicalSpace Ob) (_ : TopologicalSpace Mor)
      (G : OMA.S_mo_47118.TopGroupoid Ob Mor) (N : OMA.S_mo_47118.TDNormalSubgroupoid G),
      ¬ IsOpenMap (Quot.mk (OMA.S_mo_47118.cosetRel G N)) := by
  refine ⟨ℝ, ℝ × ℝ, inferInstance, inferInstance, G, N, ?_⟩
  intro hopen
  have hW : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < 1} :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  have hS := hopen _ hW
  have hT := hS.preimage (continuous_quot_mk (r := OMA.S_mo_47118.cosetRel G N))
  have hc : Continuous (fun t : ℝ => ((t, 5) : ℝ × ℝ)) := by fun_prop
  have hU := hT.preimage hc
  have hEq : (fun t : ℝ => ((t, 5) : ℝ × ℝ)) ⁻¹'
      (Quot.mk (OMA.S_mo_47118.cosetRel G N) ⁻¹'
        (Quot.mk (OMA.S_mo_47118.cosetRel G N) '' {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < 1})) = {0} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, hw⟩
      by_contra ht
      have hF : F w = F (t, 5) := by
        have := congrArg (Quot.lift F F_inv) hw
        exact this
      by_cases hw0 : w.1 = 0
      · simp [F, hw0, ht] at hF
      · simp only [F, hw0, ht, if_false] at hF
        rw [hF] at hw2
        norm_num at hw2
    · rintro rfl
      refine ⟨(0, 1 / 2), ⟨by norm_num, by norm_num⟩, ?_⟩
      apply Quot.sound
      refine ⟨(0, 9 / 2), Or.inl rfl, rfl, ?_⟩
      simp only [G]
      ext
      · rfl
      · norm_num
  rw [hEq] at hU
  exact not_isOpen_singleton (0 : ℝ) hU

end OMA.W263

theorem OMA.solution : type_of% @OMA.S_mo_47118.main := OMA.W263.aux
