import OMAStatements.S_mo_126421
import Mathlib

namespace OMA.W242

open Matrix

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

def pf (X Y : M4) : ℝ :=
  X 0 1 * Y 2 3 + X 2 3 * Y 0 1 - X 0 2 * Y 1 3 - X 1 3 * Y 0 2 + X 0 3 * Y 1 2 + X 1 2 * Y 0 3

theorem det4 (g : M4) : g.det =
    g 0 0 * (g 1 1 * g 2 2 * g 3 3 - g 1 1 * g 2 3 * g 3 2 - g 1 2 * g 2 1 * g 3 3
      + g 1 2 * g 2 3 * g 3 1 + g 1 3 * g 2 1 * g 3 2 - g 1 3 * g 2 2 * g 3 1)
    - g 0 1 * (g 1 0 * g 2 2 * g 3 3 - g 1 0 * g 2 3 * g 3 2 - g 1 2 * g 2 0 * g 3 3
      + g 1 2 * g 2 3 * g 3 0 + g 1 3 * g 2 0 * g 3 2 - g 1 3 * g 2 2 * g 3 0)
    + g 0 2 * (g 1 0 * g 2 1 * g 3 3 - g 1 0 * g 2 3 * g 3 1 - g 1 1 * g 2 0 * g 3 3
      + g 1 1 * g 2 3 * g 3 0 + g 1 3 * g 2 0 * g 3 1 - g 1 3 * g 2 1 * g 3 0)
    - g 0 3 * (g 1 0 * g 2 1 * g 3 2 - g 1 0 * g 2 2 * g 3 1 - g 1 1 * g 2 0 * g 3 2
      + g 1 1 * g 2 2 * g 3 0 + g 1 2 * g 2 0 * g 3 1 - g 1 2 * g 2 1 * g 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix_apply]
  ring

theorem skew_entries (X : M4) (hX : Xᵀ = -X) : ∀ i j, X j i = - X i j := by
  intro i j
  have := congrFun (congrFun hX i) j
  simpa using this

theorem pf_inv (g X Y : M4) (hX : Xᵀ = -X) (hY : Yᵀ = -Y) :
    pf (g * X * gᵀ) (g * Y * gᵀ) = g.det * pf X Y := by
  have hx := skew_entries X hX
  have hy := skew_entries Y hY
  have x00 : X 0 0 = 0 := by linarith [hx 0 0]
  have x11 : X 1 1 = 0 := by linarith [hx 1 1]
  have x22 : X 2 2 = 0 := by linarith [hx 2 2]
  have x33 : X 3 3 = 0 := by linarith [hx 3 3]
  have y00 : Y 0 0 = 0 := by linarith [hy 0 0]
  have y11 : Y 1 1 = 0 := by linarith [hy 1 1]
  have y22 : Y 2 2 = 0 := by linarith [hy 2 2]
  have y33 : Y 3 3 = 0 := by linarith [hy 3 3]
  rw [det4]
  simp only [pf, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
    hx 0 1, hx 0 2, hx 0 3, hx 1 2, hx 1 3, hx 2 3, hy 0 1, hy 0 2, hy 0 3, hy 1 2, hy 1 3, hy 2 3,
    x00, x11, x22, x33, y00, y11, y22, y33]
  ring


noncomputable def Bf (X Y : M4) : ℝ := -(1 / 2) * trace (X * Y) + (1 / 4) * pf X Y

noncomputable def B4 : LinearMap.BilinForm ℝ (LieAlgebra.Orthogonal.so (Fin 4) ℝ) :=
  LinearMap.mk₂ ℝ (fun X Y => Bf (X : M4) (Y : M4))
    (by intro X X' Y; simp [Bf, pf, Matrix.add_mul, trace_add]; ring)
    (by intro c X Y; simp [Bf, pf, trace_smul]; ring)
    (by intro X Y Y'; simp [Bf, pf, Matrix.mul_add, trace_add]; ring)
    (by intro c X Y; simp [Bf, pf, trace_smul]; ring)

theorem B4_apply (X Y : LieAlgebra.Orthogonal.so (Fin 4) ℝ) : B4 X Y = Bf (X : M4) (Y : M4) := rfl

theorem Bf_self (X : M4) (hX : Xᵀ = -X) :
    Bf X X = X 0 1 ^ 2 + X 0 2 ^ 2 + X 0 3 ^ 2 + X 1 2 ^ 2 + X 1 3 ^ 2 + X 2 3 ^ 2
      + (1 / 2) * (X 0 1 * X 2 3 - X 0 2 * X 1 3 + X 0 3 * X 1 2) := by
  have hx := skew_entries X hX
  have x00 : X 0 0 = 0 := by linarith [hx 0 0]
  have x11 : X 1 1 = 0 := by linarith [hx 1 1]
  have x22 : X 2 2 = 0 := by linarith [hx 2 2]
  have x33 : X 3 3 = 0 := by linarith [hx 3 3]
  simp only [Bf, pf, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
    hx 0 1, hx 0 2, hx 0 3, hx 1 2, hx 1 3, hx 2 3, x00, x11, x22, x33]
  ring

theorem B4_inv : OMA.S_mo_126421.IsBiInvariantMetric 4 B4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y
    rw [B4_apply, B4_apply]
    unfold Bf pf
    rw [Matrix.trace_mul_comm]
    ring
  · intro X hX0
    have hX : (X : M4)ᵀ = -(X : M4) := (LieAlgebra.Orthogonal.mem_so _ _ _).1 X.2
    rw [B4_apply, Bf_self _ hX]
    by_contra hle
    have hx := skew_entries _ hX
    have hs : (X : M4) 0 1 ^ 2 + (X : M4) 0 2 ^ 2 + (X : M4) 0 3 ^ 2 + (X : M4) 1 2 ^ 2
        + (X : M4) 1 3 ^ 2 + (X : M4) 2 3 ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ((X : M4) 0 1 + (X : M4) 2 3), sq_nonneg ((X : M4) 0 2 - (X : M4) 1 3),
        sq_nonneg ((X : M4) 0 3 + (X : M4) 1 2)]
    have h01 : (X : M4) 0 1 = 0 := by nlinarith [sq_nonneg ((X : M4) 0 1), sq_nonneg ((X : M4) 0 2), sq_nonneg ((X : M4) 0 3), sq_nonneg ((X : M4) 1 2), sq_nonneg ((X : M4) 1 3), sq_nonneg ((X : M4) 2 3)]
    have h02 : (X : M4) 0 2 = 0 := by nlinarith [sq_nonneg ((X : M4) 0 1), sq_nonneg ((X : M4) 0 2), sq_nonneg ((X : M4) 0 3), sq_nonneg ((X : M4) 1 2), sq_nonneg ((X : M4) 1 3), sq_nonneg ((X : M4) 2 3)]
    have h03 : (X : M4) 0 3 = 0 := by nlinarith [sq_nonneg ((X : M4) 0 1), sq_nonneg ((X : M4) 0 2), sq_nonneg ((X : M4) 0 3), sq_nonneg ((X : M4) 1 2), sq_nonneg ((X : M4) 1 3), sq_nonneg ((X : M4) 2 3)]
    have h12 : (X : M4) 1 2 = 0 := by nlinarith [sq_nonneg ((X : M4) 0 1), sq_nonneg ((X : M4) 0 2), sq_nonneg ((X : M4) 0 3), sq_nonneg ((X : M4) 1 2), sq_nonneg ((X : M4) 1 3), sq_nonneg ((X : M4) 2 3)]
    have h13 : (X : M4) 1 3 = 0 := by nlinarith [sq_nonneg ((X : M4) 0 1), sq_nonneg ((X : M4) 0 2), sq_nonneg ((X : M4) 0 3), sq_nonneg ((X : M4) 1 2), sq_nonneg ((X : M4) 1 3), sq_nonneg ((X : M4) 2 3)]
    have h23 : (X : M4) 2 3 = 0 := by nlinarith [sq_nonneg ((X : M4) 0 1), sq_nonneg ((X : M4) 0 2), sq_nonneg ((X : M4) 0 3), sq_nonneg ((X : M4) 1 2), sq_nonneg ((X : M4) 1 3), sq_nonneg ((X : M4) 2 3)]
    apply hX0
    apply Subtype.ext
    ext i j
    have h10 := hx 0 1
    have h20 := hx 0 2
    have h30 := hx 0 3
    have h21 := hx 1 2
    have h31 := hx 1 3
    have h32 := hx 2 3
    have x00 : (X : M4) 0 0 = 0 := by linarith [hx 0 0]
    have x11 : (X : M4) 1 1 = 0 := by linarith [hx 1 1]
    have x22 : (X : M4) 2 2 = 0 := by linarith [hx 2 2]
    have x33 : (X : M4) 3 3 = 0 := by linarith [hx 3 3]
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · intro g hg X Y X' Y' hX' hY'
    have hX : (X : M4)ᵀ = -(X : M4) := (LieAlgebra.Orthogonal.mem_so _ _ _).1 X.2
    have hY : (Y : M4)ᵀ = -(Y : M4) := (LieAlgebra.Orthogonal.mem_so _ _ _).1 Y.2
    rw [Matrix.mem_specialOrthogonalGroup_iff] at hg
    obtain ⟨hgo, hdet⟩ := hg
    have hgg : gᵀ * g = 1 := by
      have := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 hgo
      simpa [Matrix.star_eq_conjTranspose] using this
    rw [B4_apply, B4_apply, hX', hY']
    unfold Bf
    rw [pf_inv g _ _ hX hY, hdet]
    have : g * (X : M4) * gᵀ * (g * (Y : M4) * gᵀ) = g * ((X : M4) * (Y : M4)) * gᵀ := by
      calc g * (X : M4) * gᵀ * (g * (Y : M4) * gᵀ)
          = g * (X : M4) * (gᵀ * g) * (Y : M4) * gᵀ := by simp only [Matrix.mul_assoc]
        _ = g * ((X : M4) * (Y : M4)) * gᵀ := by rw [hgg]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hgg, Matrix.one_mul]
    ring

def E1 : M4 := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
def E2 : M4 := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

theorem E1so : E1 ∈ LieAlgebra.Orthogonal.so (Fin 4) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E1]

theorem E2so : E2 ∈ LieAlgebra.Orthogonal.so (Fin 4) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E2]

end OMA.W242

open Matrix OMA.W242 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126421.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 4 B4 B4_inv
  have := hc ⟨E1, E1so⟩ ⟨E2, E2so⟩
  rw [B4_apply] at this
  simp [Bf, pf, E1, E2, Matrix.trace, Fin.sum_univ_four] at this
