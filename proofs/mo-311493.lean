import OMAStatements.S_mo_311493
import Mathlib

namespace OMA.W254b
open OMA.S_mo_311493

def J : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
def Ji : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]
def cZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun p q => -(J p.1 q.2 * J p.2 q.1)
def cZi : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun p q => -(Ji p.1 q.2 * Ji p.2 q.1)
def MZ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℤ := 1 + braidAt (n := 2) cZ 0
def xZ : (Fin 2 → Fin 2) → ℤ := fun u => if u 0 ≠ u 1 then 1 else 0

theorem braid_map {n : ℕ} (c : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) (i : ℕ) :
    braidAt (n := n) (c.map (Int.castRingHom ℂ)) i =
      (braidAt (n := n) c i).map (Int.castRingHom ℂ) := by
  ext u w
  simp only [braidAt, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem hinv1 : cZ * cZi = 1 := by decide +kernel
theorem hinv2 : cZi * cZ = 1 := by decide +kernel
theorem hbraidZ : braidAt (n := 3) cZ 0 * braidAt (n := 3) cZ 1 * braidAt (n := 3) cZ 0 =
    braidAt (n := 3) cZ 1 * braidAt (n := 3) cZ 0 * braidAt (n := 3) cZ 1 := by decide +kernel
theorem hx1 : MZ.mulVec xZ ≠ 0 := by decide +kernel
theorem hx2 : (MZ * MZ).mulVec xZ = 0 := by decide +kernel


noncomputable def cC : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := cZ.map (Int.castRingHom ℂ)

theorem cC_unit : IsUnit cC := by
  refine ⟨⟨cC, cZi.map (Int.castRingHom ℂ), ?_, ?_⟩, rfl⟩
  · rw [cC, ← Matrix.map_mul, hinv1, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [cC, ← Matrix.map_mul, hinv2, Matrix.map_one _ (map_zero _) (map_one _)]

theorem cC_braid : braidAt (n := 3) cC 0 * braidAt (n := 3) cC 1 * braidAt (n := 3) cC 0 =
    braidAt (n := 3) cC 1 * braidAt (n := 3) cC 0 * braidAt (n := 3) cC 1 := by
  simp only [cC, braid_map, ← Matrix.map_mul, hbraidZ]

theorem univ2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide

theorem word_one : Classical.epsilon (IsReducedWord 2 (1 : Equiv.Perm (Fin 2))) = [] := by
  have h0 : IsReducedWord 2 (1 : Equiv.Perm (Fin 2)) [] :=
    ⟨⟨by simp, by simp⟩, fun l' _ => by simp⟩
  have h1 := Classical.epsilon_spec (p := IsReducedWord 2 (1 : Equiv.Perm (Fin 2))) ⟨[], h0⟩
  have h2 := h1.2 [] h0.1
  exact List.length_eq_zero_iff.mp (Nat.le_zero.mp h2)

theorem word_swap :
    Classical.epsilon (IsReducedWord 2 (Equiv.swap (0 : Fin 2) 1)) = [0] := by
  have hw : IsWord 2 (Equiv.swap (0 : Fin 2) 1) [0] := by
    refine ⟨by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    decide
  have h0 : IsReducedWord 2 (Equiv.swap (0 : Fin 2) 1) [0] := by
    refine ⟨hw, fun l' hl' => ?_⟩
    rcases l' with _ | ⟨a, l'⟩
    · exfalso
      have := hl'.2
      simp only [List.map_nil, List.prod_nil] at this
      revert this
      decide
    · simp
  have h1 := Classical.epsilon_spec (p := IsReducedWord 2 (Equiv.swap (0 : Fin 2) 1)) ⟨[0], h0⟩
  have h2 := h1.2 [0] hw
  generalize Classical.epsilon (IsReducedWord 2 (Equiv.swap (0 : Fin 2) 1)) = l at h1 h2
  rcases l with _ | ⟨a, l⟩
  · exfalso
    have := h1.1.2
    simp only [List.map_nil, List.prod_nil] at this
    revert this
    decide
  · rcases l with _ | ⟨b, l⟩
    · have := h1.1.1 a (by simp)
      have ha : a = 0 := by omega
      rw [ha]
    · simp at h2

theorem shuffle_two : shuffle cC 2 = (2 : ℂ)⁻¹ • MZ.map (Int.castRingHom ℂ) := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  unfold shuffle
  rw [univ2, Finset.sum_pair hne]
  unfold lift
  rw [word_one, word_swap]
  simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one]
  have hm : (1 + braidAt (n := 2) cZ 0).map (Int.castRingHom ℂ) =
      1 + (braidAt (n := 2) cZ 0).map (Int.castRingHom ℂ) := by
    ext u w
    by_cases huw : u = w <;> simp [huw]
  rw [MZ, hm, cC, braid_map]
  norm_num [Nat.factorial]

end OMA.W254b

open OMA.W254b OMA.S_mo_311493 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311493.main) := by
  intro h
  have key := (h 2 cC cC_unit cC_braid 2 (fun u => ((xZ u : ℤ) : ℂ))).mpr
  have hcomp : (fun u => ((xZ u : ℤ) : ℂ)) = (Int.castRingHom ℂ) ∘ xZ := rfl
  rw [shuffle_two, hcomp] at key
  have e1 : ∀ M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℤ,
      (M.map (Int.castRingHom ℂ)).mulVec ((Int.castRingHom ℂ) ∘ xZ) =
        (Int.castRingHom ℂ) ∘ (M.mulVec xZ) := by
    intro M
    funext u
    exact ((Int.castRingHom ℂ).map_mulVec M xZ u).symm
  have hsq : ((2 : ℂ)⁻¹ • MZ.map (Int.castRingHom ℂ)) ^ 2 =
      ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • (MZ * MZ).map (Int.castRingHom ℂ) := by
    rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.map_mul]
  have h2 : (((2 : ℂ)⁻¹ • MZ.map (Int.castRingHom ℂ)) ^ 2).mulVec ((Int.castRingHom ℂ) ∘ xZ) = 0 := by
    rw [hsq, Matrix.smul_mulVec, e1, hx2]
    funext u
    simp
  have h3 := key h2
  rw [Matrix.smul_mulVec, e1] at h3
  apply hx1
  funext u
  have := congrFun h3 u
  simpa using this
