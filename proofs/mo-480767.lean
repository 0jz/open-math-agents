import OMAStatements.S_mo_480767
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_480767.main := by
  intro n a
  obtain ⟨s₀, -, hs₀⟩ := (Finset.univ : Finset (Fin n → Bool)).exists_min_image
    (fun s => |OMA.S_mo_480767.signedSum a s|) Finset.univ_nonempty
  refine ⟨s₀, fun s => hs₀ s (Finset.mem_univ _), ?_, ?_, ?_, ?_⟩
  · positivity
  · unfold OMA.S_mo_480767.rademacherExpectation
    gcongr
    exact Finset.single_le_sum (f := fun s => Real.exp (-|OMA.S_mo_480767.signedSum a s| / 2))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ s₀)
  · unfold OMA.S_mo_480767.rademacherExpectation
    rw [div_le_iff₀ (by positivity)]
    calc (∑ s : Fin n → Bool, Real.exp (-|OMA.S_mo_480767.signedSum a s| / 2))
        ≤ ∑ _s : Fin n → Bool, Real.exp (-|OMA.S_mo_480767.signedSum a s₀| / 2) := by
          apply Finset.sum_le_sum
          intro s _
          apply Real.exp_le_exp.mpr
          have := hs₀ s (Finset.mem_univ _)
          linarith
      _ = _ := by
          simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
          ring
  · have h1 : Real.exp (-|OMA.S_mo_480767.signedSum a s₀| / 2) ≠ 0 := (Real.exp_pos _).ne'
    have h2 : (2:ℝ)^n ≠ 0 := by positivity
    field_simp
