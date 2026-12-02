import OMAStatements.S_mo_156921
import Mathlib

open OMA.S_mo_156921 in
theorem OMA.solution : type_of% @OMA.S_mo_156921.main := by
  intro β _ p f hp hsum hdep hind b z
  by_cases hf : f 0 = f 1
  · have hall : ∀ b', f b' = f 0 := by intro b'; fin_cases b' <;> simp [hf]
    by_cases hz : f 0 = z
    · have hfil : (Finset.univ.filter (fun b' => f b' = z)) = Finset.univ := by
        ext b'; simp [hall b', hz]
      rw [hfil, if_pos (by rw [hall b, hz])]
      have h1 : ∑ b', pY p b' = 1 := by
        simp only [pY]; rw [Finset.sum_comm]; exact hsum
      rw [h1, mul_one]
    · have hfil : (Finset.univ.filter (fun b' => f b' = z)) = ∅ := by
        ext b'; simp [hall b', hz]
      rw [hfil, if_neg (by rw [hall b]; exact hz)]
      simp
  · exfalso
    obtain ⟨a, b0, hne⟩ := hdep
    apply hne
    have h := hind a (f b0)
    obtain rfl | rfl : b0 = 0 ∨ b0 = 1 := by fin_cases b0 <;> simp
    · have hfil : (Finset.univ.filter (fun b' => f b' = f 0)) = {0} := by
        ext b'; fin_cases b' <;> simp [hf, Ne.symm hf]
      rw [hfil] at h
      simpa using h
    · have hfil : (Finset.univ.filter (fun b' => f b' = f 1)) = {1} := by
        ext b'; fin_cases b' <;> simp [hf, Ne.symm hf]
      rw [hfil] at h
      simpa using h
