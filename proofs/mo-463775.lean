import OMAStatements.S_mo_463775
import Mathlib

theorem OMA.sq_single {R : Type*} [Ring R] (a b : R) (n m : ℤ) :
    OMA.S_mo_463775.square (AddMonoidAlgebra.single a n) (AddMonoidAlgebra.single b m) =
      AddMonoidAlgebra.single (a * b) (n * m) := by
  unfold OMA.S_mo_463775.square
  rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, MonoidAlgebra.ofCoeff_single,
    MonoidAlgebra.ofCoeff_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
    AddMonoidAlgebra.ofCoeff_single]

theorem OMA.solution : type_of% @OMA.S_mo_463775.main := by
  refine ⟨?_, ?_⟩
  · intro R _ r s t e
    constructor
    · simp only [e, AddMonoidAlgebra.single_mul_single, OMA.sq_single, mul_add, mul_one]
    · simp only [e, AddMonoidAlgebra.single_mul_single, OMA.sq_single, add_mul, mul_one]
  · refine ⟨AddMonoidAlgebra.single 1 2, AddMonoidAlgebra.single 0 1,
      AddMonoidAlgebra.single 0 1, ?_⟩
    simp only [AddMonoidAlgebra.single_mul_single, OMA.sq_single]
    intro h
    have h2 := congrArg (fun x => x.coeff 0) h
    simp [AddMonoidAlgebra.coeff_single] at h2
