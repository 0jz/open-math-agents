import OMAStatements.S_mo_222682
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_222682.main := by
  intro a b c d h1 hb hc h4 hdet
  by_cases hs : a + d = 0
  · have hd : d = -a := by by_contra h_c; push_neg at h_c; grind
    have hbad : (1 : ℂ) = -1 := by
      calc
        (1 : ℂ) = a ^ 2 + b * c := h1.symm
        _ = -(a * d - b * c) := by rw [hd]; ring
        _ = -1 := by rw [hdet]
    exfalso
    norm_num at hbad
  · have hb0 : b = 0 := by
      rcases mul_eq_zero.mp hb with h | h
      · exact h
      · exact False.elim (hs h)
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp hc with h | h
      · exact h
      · exact False.elim (hs h)
    have ha : a ^ 2 = 1 := by simpa [hb0, hc0] using h1
    have had : a * d = 1 := by simpa [hb0, hc0] using hdet
    have hfac : (a - 1) * (a + 1) = 0 := by
      calc
        (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
        _ = 0 := by rw [ha]; ring
    rcases mul_eq_zero.mp hfac with ham | hap
    · left
      have ha1 : a = 1 := sub_eq_zero.mp ham
      have hd1 : d = 1 := by
        rw [ha1] at had
        simpa using had
      exact ⟨ha1, hb0, hc0, hd1⟩
    · right
      have ham1 : a = -1 := by
        exact (add_eq_zero_iff_eq_neg.mp hap)
      have hd1 : d = -1 := by
        rw [ham1] at had
        norm_num at had ⊢
        by_contra h_c; push_neg at h_c
        grind
      exact ⟨ham1, hb0, hc0, hd1⟩
