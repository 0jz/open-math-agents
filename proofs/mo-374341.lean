import OMAStatements.S_mo_374341
import Mathlib

namespace OMA.W278B

lemma above {K : ℕ} {x y : Fin K → ℕ} {i : Fin K} (h : IsGreatest {j | x j ≠ y j} i)
    (l : Fin K) (hl : i < l) : x l = y l := by
  by_contra hne
  exact absurd (h.2 hne) (not_le.mpr hl)

lemma exists_greatest {K : ℕ} {x y : Fin K → ℕ} (hxy : x ≠ y) :
    ∃ i, IsGreatest {j | x j ≠ y j} i := by
  classical
  have hne : (Finset.univ.filter fun j => x j ≠ y j).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  refine ⟨(Finset.univ.filter fun j => x j ≠ y j).max' hne, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  · intro j hj
    exact Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

lemma uniq {K : ℕ} {x y : Fin K → ℕ} {i j : Fin K} (hi : IsGreatest {l | x l ≠ y l} i)
    (hj : IsGreatest {l | y l ≠ x l} j) : i = j := by
  apply le_antisymm
  · exact hj.2 (fun h => hi.1 h.symm)
  · exact hi.2 (fun h => hj.1 h.symm)

lemma succ_trans {K : ℕ} {x y z : Fin K → ℕ} (h1 : OMA.S_mo_374341.Succ x y)
    (h2 : OMA.S_mo_374341.Succ y z) : OMA.S_mo_374341.Succ x z := by
  obtain ⟨_, i, hi, hxi⟩ := h1
  obtain ⟨_, j, hj, hyj⟩ := h2
  have key : z (max i j) < x (max i j) := by
    rcases lt_trichotomy i j with h | h | h
    · rw [max_eq_right h.le, above hi j h]; exact hyj
    · subst h; rw [max_self]; omega
    · rw [max_eq_left h.le, ← above hj i h]; exact hxi
  have hk : IsGreatest {l | x l ≠ z l} (max i j) := by
    refine ⟨fun h => by simp only [h] at key; omega, ?_⟩
    intro l hl
    by_contra hlt
    rw [not_le] at hlt
    have a1 := above hi l (lt_of_le_of_lt (le_max_left _ _) hlt)
    have a2 := above hj l (lt_of_le_of_lt (le_max_right _ _) hlt)
    exact hl (a1.trans a2)
  refine ⟨fun h => ?_, _, hk, key⟩
  subst h; omega

end OMA.W278B

theorem OMA.solution : type_of% @OMA.S_mo_374341.main := by
  intro K
  refine ⟨fun x => Or.inl rfl, ?_, ?_, ?_⟩
  · rintro x y (h | ⟨_, i, hi, hxi⟩) (h' | ⟨_, j, hj, hyj⟩)
    · exact h
    · exact h
    · exact h'.symm
    · have := OMA.W278B.uniq hi hj
      subst this
      omega
  · rintro x y z (h | h) (h' | h')
    · exact Or.inl (h.trans h')
    · subst h; exact Or.inr h'
    · subst h'; exact Or.inr h
    · exact Or.inr (OMA.W278B.succ_trans h h')
  · intro x y
    by_cases hxy : x = y
    · exact Or.inl (Or.inl hxy)
    obtain ⟨i, hi⟩ := OMA.W278B.exists_greatest hxy
    rcases lt_or_gt_of_ne hi.1 with h | h
    · refine Or.inr (Or.inr ⟨Ne.symm hxy, i, ⟨fun e => hi.1 e.symm, fun j hj => hi.2 (fun e => hj e.symm)⟩, h⟩)
    · exact Or.inl (Or.inr ⟨hxy, i, hi, h⟩)
