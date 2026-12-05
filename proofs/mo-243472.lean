import OMAStatements.S_mo_243472
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243472.main) := by
  intro h
  have hsvd : OMA.S_mo_243472.IsSVD (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 := by
    unfold OMA.S_mo_243472.IsSVD
    refine ⟨by simp, by simp, fun _ _ _ => rfl, fun _ _ => by simp, by simp⟩
  obtain ⟨u, d, v, -, -, -, hev, -, hd, -⟩ := h 1 1 0 1 1 0 1 hsvd
  obtain ⟨a, b, hda, -⟩ := hd 0 0
  have hEq : (fun t => d t 0 0) =ᶠ[nhds 0] (fun t : ℝ => |t|) := by
    filter_upwards [hev] with t ht
    unfold OMA.S_mo_243472.IsSVD at ht
    obtain ⟨hu, hv, -, hpos, hA⟩ := ht
    have hu' : u t 0 0 * u t 0 0 = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hu 0) 0
    have hv' : v t 0 0 * v t 0 0 = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hv 0) 0
    have hA' : t = u t 0 0 * d t 0 0 * v t 0 0 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hA 0) 0
    have h1 : |u t 0 0| = 1 := by
      have h3 : |u t 0 0| * |u t 0 0| = 1 := by rw [← abs_mul, hu', abs_one]
      nlinarith [abs_nonneg (u t 0 0)]
    have h2 : |v t 0 0| = 1 := by
      have h3 : |v t 0 0| * |v t 0 0| = 1 := by rw [← abs_mul, hv', abs_one]
      nlinarith [abs_nonneg (v t 0 0)]
    have h4 : |t| = |u t 0 0| * |d t 0 0| * |v t 0 0| := by
      rw [← abs_mul, ← abs_mul, ← hA']
    rw [h1, h2, abs_of_nonneg (hpos 0 0)] at h4
    show d t 0 0 = |t|
    rw [h4]
    ring
  have habs : HasDerivAt (fun t : ℝ => |t|) a 0 := hda.congr_of_eventuallyEq hEq.symm
  exact not_differentiableAt_abs_zero habs.differentiableAt
