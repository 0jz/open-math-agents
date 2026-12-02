import OMAStatements.S_mo_268475
import Mathlib

open OMA.S_mo_268475

theorem OMA.solution : type_of% @OMA.S_mo_268475.main := by
  intro k _ _ hchar
  let φ : (Fin 3 → k) →ₗ[k] k := LinearMap.proj 1
  refine ⟨φ, ?_, ?_⟩
  · intro h0
    have h1 := LinearMap.congr_fun h0 ![0, 1, 0]
    simp [φ] at h1
  · intro g f f' hquad
    have h10 := hquad ![1, 0]
    have h01 := hquad ![0, 1]
    have h11 := hquad ![1, 1]
    have htwo : (2 : k) = 0 := CharP.cast_eq_zero k 2
    have hadd_self : ∀ x : k, x + x = 0 := fun x => by
      have : x + x = 2 * x := by ring
      rw [this, htwo, zero_mul]
    have hdet : (g : Matrix (Fin 2) (Fin 2) k) 0 0 * (g : Matrix (Fin 2) (Fin 2) k) 1 1 -
        (g : Matrix (Fin 2) (Fin 2) k) 0 1 * (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 1 := by
      have hd := g.2
      rw [Matrix.det_fin_two] at hd
      exact hd
    have hsub : quad f' ![1, 1] - quad f' ![1, 0] - quad f' ![0, 1] = f' 1 := by
      simp [quad]
      ring
    have hrhs :
        quad f ((g : Matrix (Fin 2) (Fin 2) k).transpose.mulVec ![1, 1]) -
        quad f ((g : Matrix (Fin 2) (Fin 2) k).transpose.mulVec ![1, 0]) -
        quad f ((g : Matrix (Fin 2) (Fin 2) k).transpose.mulVec ![0, 1]) = f 1 := by
      set a := (g : Matrix (Fin 2) (Fin 2) k) 0 0
      set b := (g : Matrix (Fin 2) (Fin 2) k) 0 1
      set c := (g : Matrix (Fin 2) (Fin 2) k) 1 0
      set d := (g : Matrix (Fin 2) (Fin 2) k) 1 1
      simp only [quad, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
        add_zero, zero_add]
      have hcalc :
          (f 0 * (a + c) ^ 2 + f 1 * (a + c) * (b + d) + f 2 * (b + d) ^ 2) -
          (f 0 * a ^ 2 + f 1 * a * b + f 2 * b ^ 2) -
          (f 0 * c ^ 2 + f 1 * c * d + f 2 * d ^ 2) =
          (f 0 * a * c + f 0 * a * c) + (f 2 * b * d + f 2 * b * d) +
          f 1 * ((a * d - b * c) + (b * c + b * c)) := by ring
      rw [hcalc]
      simp only [hadd_self, hdet, add_zero, zero_add, mul_one]
    change f' 1 = f 1
    rw [← hsub, h11, h10, h01, hrhs]
