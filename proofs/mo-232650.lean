import OMAStatements.S_mo_232650
import Mathlib

namespace OMA.S_mo_232650

private lemma closure_S : closure S = Set.univ := by
  ext ⟨x, y⟩
  simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(if x = 0 then ((ε / 2 : ℝ) : ℂ) else x, y), ?_, ?_⟩
  · change (if x = 0 then ((ε / 2 : ℝ) : ℂ) else x) ≠ 0 ∨ y = 0
    left
    split_ifs with hx
    · exact_mod_cast (ne_of_gt (half_pos hε))
    · exact hx
  · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    split_ifs with hx
    · subst hx
      rw [dist_zero_left]
      have hnorm : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt (half_pos hε))]
      rw [hnorm]
      linarith
    · rw [dist_self]; exact hε

private lemma not_isOpen_S : ¬ IsOpen S := by
  intro hopen
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ S := Or.inr rfl
  rcases Metric.isOpen_iff.mp hopen (0, 0) h0 with ⟨ε, hε, hball⟩
  have hmem : ((0 : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_zero_right]
    have hnorm : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt (half_pos hε))]
    rw [hnorm, max_eq_right (le_of_lt (half_pos hε))]
    linarith
  have hS : ((0 : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ S := hball hmem
  rcases hS with h1 | h2
  · exact h1 rfl
  · dsimp only at h2
    have : (ε / 2 : ℝ) = 0 := by exact_mod_cast h2
    linarith

private lemma not_isLocallyClosed_S : ¬ IsLocallyClosed S := by
  intro hlc
  rcases hlc with ⟨U, F, hU, hF, hEq⟩
  have hF_univ : F = Set.univ := by
    have hsub : closure S ⊆ F := hEq ▸ closure_minimal Set.inter_subset_right hF
    rw [closure_S] at hsub
    exact Set.univ_subset_iff.mp hsub
  rw [hF_univ, Set.inter_univ] at hEq
  exact not_isOpen_S (hEq ▸ hU)

private lemma not_locallyCompactSpace_S : ¬ LocallyCompactSpace S := by
  intro hlc
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ S := Or.inr rfl
  obtain ⟨K, hKcomp, hKmem⟩ :=
    exists_compact_mem_nhds (⟨((0 : ℂ), (0 : ℂ)), h0⟩ : S)
  rw [nhds_induced, Filter.mem_comap] at hKmem
  rcases hKmem with ⟨V, hVnhds, hVK⟩
  rcases Metric.mem_nhds_iff.mp hVnhds with ⟨ε, hε, hball⟩
  have hKimg_comp : IsCompact ((Subtype.val : S → ℂ × ℂ) '' K) :=
    hKcomp.image continuous_subtype_val
  have hKimg_closed : IsClosed ((Subtype.val : S → ℂ × ℂ) '' K) := hKimg_comp.isClosed
  have hp_clos : ((0 : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ closure ((Subtype.val : S → ℂ × ℂ) '' K) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    let r : ℝ := min (ε / 2) (δ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hδ)
    have hr_eps : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hr_del : r < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hqS : (((r : ℝ) : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ S := by
      left; dsimp only; exact_mod_cast (ne_of_gt hr_pos)
    have hqV : (((r : ℝ) : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ V := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      have h1 : ‖((r : ℝ) : ℂ)‖ = r := by
        rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
      have h2 : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt (half_pos hε))]
      rw [h1, h2]
      exact max_lt hr_eps (by linarith)
    have hqK : (⟨(((r : ℝ) : ℂ), ((ε / 2 : ℝ) : ℂ)), hqS⟩ : S) ∈ K := hVK hqV
    refine ⟨(((r : ℝ) : ℂ), ((ε / 2 : ℝ) : ℂ)), ⟨_, hqK, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_zero_left]
    have h1 : ‖((r : ℝ) : ℂ)‖ = r := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
    rw [h1]
    exact hr_del
  rw [hKimg_closed.closure_eq] at hp_clos
  rcases hp_clos with ⟨⟨p, hpS⟩, _, hpeq⟩
  dsimp only at hpeq
  rw [hpeq] at hpS
  rcases hpS with h1 | h2
  · exact h1 rfl
  · dsimp only at h2
    have : (ε / 2 : ℝ) = 0 := by exact_mod_cast h2
    linarith

end OMA.S_mo_232650

theorem OMA.solution : type_of% @OMA.S_mo_232650.main :=
  ⟨OMA.S_mo_232650.not_isLocallyClosed_S, OMA.S_mo_232650.not_locallyCompactSpace_S⟩
