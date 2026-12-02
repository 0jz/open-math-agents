import OMAStatements.S_mo_388887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_388887.main := by
  have key : ∀ f : ZMod 2 →+ ZMod 2, OMA.S_mo_388887.Realized f → f = 0 := by
    rintro f ⟨B, _, i, q, hi, hq, hker, h⟩
    ext x
    obtain ⟨b, rfl⟩ := hq x
    have h2 : (2 • b) ∈ q.ker := by
      rw [AddMonoidHom.mem_ker, map_nsmul]
      generalize q b = y
      fin_cases y <;> decide
    rw [hker] at h2
    obtain ⟨a, ha⟩ := h2
    have h4 : (4 : ℕ) • b = i (2 • a) := by
      rw [map_nsmul, ha, ← mul_nsmul]
    have : (2 : ℕ) • a = 0 := by
      fin_cases a <;> decide
    apply hi
    rw [h b, h4, this, map_zero, AddMonoidHom.zero_apply, map_zero]
  refine ⟨key, fun hR => ?_⟩
  have := key _ hR
  have h1 := congrArg (fun g => g 1) this
  simp at h1
