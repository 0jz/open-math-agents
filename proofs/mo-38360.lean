import OMAStatements.S_mo_38360
import Mathlib

namespace OMA.W259K

open OMA.S_mo_38360 Matrix

theorem tp_mul (d : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    tensorPower d A * tensorPower d B = tensorPower d (A * B) := by
  ext x z
  simp only [Matrix.mul_apply, tensorPower]
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [Finset.prod_mul_distrib]

theorem tp_one (d : ℕ) : tensorPower d (1 : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
  ext x z
  simp only [tensorPower, Matrix.one_apply]
  by_cases h : x = z
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ z i := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem inv_base (k : Fin 3) : inverse k * base k = 1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [inverse, base, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem base_inv (k : Fin 3) : base k * inverse k = 1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [inverse, base, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem rc_inj (d : ℕ) : Function.Injective (@rationalCounts d) := by
  intro v w h
  funext x
  have := congrFun h x
  simp only [rationalCounts] at this
  exact_mod_cast this

theorem key (d n : ℕ) (k : Fin 3) (y : Word d → ℚ) :
    transformedMass d n (base k) y =
      originalMass d n (tensorPower d (inverse k) *ᵥ y) := by
  classical
  have hUT : tensorPower d (inverse k) * tensorPower d (base k) = 1 := by
    rw [tp_mul, inv_base, tp_one]
  have hTU : tensorPower d (base k) * tensorPower d (inverse k) = 1 := by
    rw [tp_mul, base_inv, tp_one]
  have hiff : ∀ c : Word d → ℚ,
      tensorPower d (base k) *ᵥ c = y ↔ c = tensorPower d (inverse k) *ᵥ y := by
    intro c
    constructor
    · intro h
      rw [← h, Matrix.mulVec_mulVec, hUT, Matrix.one_mulVec]
    · intro h
      rw [h, Matrix.mulVec_mulVec, hTU, Matrix.one_mulVec]
  unfold transformedMass originalMass
  simp only [hiff]
  split_ifs with h
  · obtain ⟨hm, hc⟩ := h.choose_spec
    rw [Finset.sum_eq_single h.choose]
    · rw [if_pos hc]
    · intro b _ hb
      rw [if_neg]
      intro hb2
      exact hb (rc_inj d (hb2.trans hc.symm))
    · intro hn
      exact absurd hm hn
  · apply Finset.sum_eq_zero
    intro v hv
    rw [if_neg]
    intro hv2
    exact h ⟨v, hv, hv2⟩

end OMA.W259K

theorem OMA.solution : type_of% @OMA.S_mo_38360.main := by
  intro d n k y
  exact OMA.W259K.key d n k y
