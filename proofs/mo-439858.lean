import OMAStatements.S_mo_439858

namespace OMA.P_mo_439858

theorem solution : type_of% @OMA.S_mo_439858.main := by
  intro n D e f P hP hzero
  refine ⟨MvPolynomial.rename e P, ?_, fun z => ?_⟩
  · intro h0
    apply hP
    exact MvPolynomial.rename_injective e e.injective (by simpa using h0)
  · rw [MvPolynomial.eval_rename]
    exact hzero z

end OMA.P_mo_439858

theorem OMA.solution : type_of% @OMA.S_mo_439858.main :=
  OMA.P_mo_439858.solution
