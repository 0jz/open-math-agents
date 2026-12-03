import OMAStatements.S_mo_389251

namespace OMA.P_mo_389251

open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_389251.main := by
  intro n a q k _
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  have hqj : q ^ (j ^ 2) ≠ 0 := pow_ne_zero _ hq_ne
  have hqk : q ^ (k ^ 2) ≠ 0 := pow_ne_zero _ hq_ne
  have hadd : q ^ ((k + j) ^ 2) = q ^ (k ^ 2) * q ^ (j ^ 2) * q ^ (2 * k * j) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  have hq2 : q ^ (2 * k * j) = Complex.exp (Complex.I * (k : ℂ)) ^ j := by
    dsimp only [q]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hadd, hq2]
  field_simp [hqj, hqk]

end OMA.P_mo_389251

theorem OMA.solution : type_of% @OMA.S_mo_389251.main :=
  OMA.P_mo_389251.solution
