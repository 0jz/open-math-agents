import OMAStatements.S_mo_462857
import Mathlib

theorem OMA.W242.aux.{u} :
    ∀ (n : ℕ) (Ω : Type u) [Fintype Ω] [DecidableEq Ω]
      (alpha : ℝ) (weights : Ω → ℝ) (labels : Ω → Fin n → ℕ),
      OMA.S_mo_462857.IsCRPDiscoveryLaw Ω alpha weights labels →
        OMA.S_mo_462857.expectedArrivalTimeSum Ω weights labels =
          ∑ i : Fin n, (((i.val : ℝ) + 1) * (alpha / (alpha + (i.val : ℝ)))) := by
  intro n Ω _ _ alpha weights labels h
  unfold OMA.S_mo_462857.IsCRPDiscoveryLaw at h
  obtain ⟨-, -, -, h4⟩ := h
  unfold OMA.S_mo_462857.expectedArrivalTimeSum OMA.S_mo_462857.arrivalTimeSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h4 i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_462857.main := OMA.W242.aux
