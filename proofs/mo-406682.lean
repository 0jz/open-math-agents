import OMAStatements.S_mo_406682
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406682.main) := by
  intro h
  let P : Fin 3 → ℝ × ℝ := ![(0, 0), (2, 0), (0, 2)]
  have hP : Function.Injective P := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [P, Prod.ext_iff]
  obtain ⟨a, ⟨i, j, hij, hne⟩, hz⟩ := h 3 le_rfl P hP
  have e1 := hz 0 1 (by decide)
  have e2 := hz 0 2 (by decide)
  have e3 := hz 1 2 (by decide)
  simp [OMA.S_mo_406682.polyEval, OMA.S_mo_406682.mid, P, Finset.sum_range_succ] at e1 e2 e3
  have h00 : a 0 0 = 0 := by linarith
  have h10 : a 1 0 = 0 := by linarith
  have h01 : a 0 1 = 0 := by linarith
  have hi : i ≤ 1 := by omega
  have hj : j ≤ 1 := by omega
  interval_cases i <;> interval_cases j <;> simp_all
