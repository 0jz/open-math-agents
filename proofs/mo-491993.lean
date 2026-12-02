import OMAStatements.S_mo_491993
import Mathlib

namespace OMA.P491993

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

noncomputable instance instNR : NormedRing M2 := Matrix.linftyOpNormedRing
noncomputable instance instNA : NormedAlgebra ℂ M2 := Matrix.linftyOpNormedAlgebra
instance instN1 : NormOneClass M2 := Matrix.linfty_opNormOneClass
instance instCS : CompleteSpace M2 := FiniteDimensional.complete ℂ M2

lemma norm2 (A : M2) : ‖A‖ = max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖) := by
  rw [Matrix.linfty_opNorm_def]
  simp [Fin.univ_succ]

lemma phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ z * u = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · refine ⟨(‖z‖ : ℂ) / z, ?_, ?_⟩
    · rw [norm_div]; simp [hz]
    · field_simp

lemma cont : Continuous (fun A : M2 => A.conjTranspose) := by
  exact continuous_id.matrix_conjTranspose

lemma sand_row (a : M2) (i0 : Fin 2) (hmax : ‖a‖ = ‖a i0 0‖ + ‖a i0 1‖) :
    ∃ b c : M2, ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ b.conjTranspose * a * c = c.conjTranspose * a.conjTranspose * b ∧
      ‖b.conjTranspose * a * c‖ = ‖a‖ := by
  obtain ⟨u0, hu0, e0⟩ := phase (a i0 0)
  obtain ⟨u1, hu1, e1⟩ := phase (a i0 1)
  let b : M2 := Matrix.of fun i k => if i = i0 ∧ k = 0 then (1 : ℂ) else 0
  let c : M2 := !![u0, 0; u1, 0]
  have hx : b.conjTranspose * a * c = !![((‖a‖ : ℝ) : ℂ), 0; 0, 0] := by
    rw [hmax]
    ext i k
    have h01 : i0 = 0 ∨ i0 = 1 := by fin_cases i0 <;> simp
    rcases h01 with rfl | rfl <;> fin_cases i <;> fin_cases k <;>
      simp [b, c, Matrix.mul_apply, Fin.sum_univ_two, e0, e1]
  refine ⟨b, c, ?_, ?_, ?_, ?_⟩
  · rw [norm2]; fin_cases i0 <;> simp [b]
  · rw [norm2]; simp [c, hu0, hu1]
  · have hs : c.conjTranspose * a.conjTranspose * b = (b.conjTranspose * a * c).conjTranspose := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hs, hx]
    ext i k
    fin_cases i <;> fin_cases k <;> simp
  · rw [hx, norm2]; simp

lemma sand (a : M2) :
    ∃ b c : M2, ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ b.conjTranspose * a * c = c.conjTranspose * a.conjTranspose * b ∧
      ‖b.conjTranspose * a * c‖ = ‖a‖ := by
  rcases le_total (‖a 0 0‖ + ‖a 0 1‖) (‖a 1 0‖ + ‖a 1 1‖) with hle | hle
  · exact sand_row a 1 (by rw [norm2, max_eq_right hle])
  · exact sand_row a 0 (by rw [norm2, max_eq_left hle])

end OMA.P491993

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491993.main) := by
  intro h
  have key := h OMA.P491993.M2 (fun A => A.conjTranspose)
    ⟨OMA.P491993.cont, fun A => Matrix.conjTranspose_conjTranspose A,
      fun a b => Matrix.conjTranspose_add a b, fun z a => Matrix.conjTranspose_smul z a,
      fun a b => Matrix.conjTranspose_mul a b⟩ OMA.P491993.sand !![1, 1; 0, 0]
  rw [OMA.P491993.norm2, OMA.P491993.norm2] at key
  have e : (!![1, 1; 0, 0] : OMA.P491993.M2).conjTranspose * !![1, 1; 0, 0] = !![1, 1; 1, 1] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e] at key
  norm_num at key

