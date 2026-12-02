import OMAStatements.S_mo_137321
import Mathlib

theorem OMA.W230.aux (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ)
    (U : Matrix (Fin n) (Fin m) ℝ) (hU : ∀ i j, 0 ≤ U i j)
    (hUA : U * A.map (Int.cast : ℤ → ℝ) = 1)
    (hb : ∀ i, (Matrix.mulVec U (fun j => (b j : ℝ))) i ≤ (B : ℝ))
    (x : Fin n → ℝ) (hx : x ∈ OMA.S_mo_137321.realPoints A b) (i : Fin n) : x i ≤ B := by
  have h1 : x = Matrix.mulVec U (Matrix.mulVec (A.map (Int.cast : ℤ → ℝ)) x) := by
    rw [Matrix.mulVec_mulVec, hUA, Matrix.one_mulVec]
  have h2 : x i = ∑ j, U i j * (Matrix.mulVec (A.map (Int.cast : ℤ → ℝ)) x) j := by
    conv_lhs => rw [h1]
    rfl
  rw [h2]
  refine le_trans ?_ (hb i)
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (hx j) (hU i j)

theorem OMA.W230.aux2 (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ)
    (V : Matrix (Fin n) (Fin m) ℝ) (hV : ∀ i j, 0 ≤ V i j)
    (hVA : V * A.map (Int.cast : ℤ → ℝ) = -1)
    (hb : ∀ i, (Matrix.mulVec V (fun j => (b j : ℝ))) i ≤ (B : ℝ))
    (x : Fin n → ℝ) (hx : x ∈ OMA.S_mo_137321.realPoints A b) (i : Fin n) : -x i ≤ B := by
  have h1 : -x = Matrix.mulVec V (Matrix.mulVec (A.map (Int.cast : ℤ → ℝ)) x) := by
    rw [Matrix.mulVec_mulVec, hVA, Matrix.neg_mulVec, Matrix.one_mulVec]
  have h2 : -x i = ∑ j, V i j * (Matrix.mulVec (A.map (Int.cast : ℤ → ℝ)) x) j := by
    have h3 := congrFun h1 i
    rw [Pi.neg_apply] at h3
    rw [h3]
    rfl
  rw [h2]
  refine le_trans ?_ (hb i)
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (hx j) (hV i j)

theorem OMA.solution : type_of% @OMA.S_mo_137321.main := by
  intro m n A b
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    unfold OMA.S_mo_137321.search
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨_, hw⟩
    · rintro ⟨x, hx⟩
      have hmem : (fun i => (x i : ℝ)) ∈ OMA.S_mo_137321.realPoints A b := by
        intro i
        have := hx i
        have h3 : (Matrix.mulVec (A.map (Int.cast : ℤ → ℝ)) (fun i => (x i : ℝ))) i
            = ((Matrix.mulVec A x i : ℤ) : ℝ) := by
          simp [Matrix.mulVec, dotProduct]
        rw [h3]
        exact_mod_cast this
      have hbd : ∀ i, |x i| ≤ (B : ℤ) := by
        intro i
        have := hB _ hmem i
        exact_mod_cast this
      refine ⟨fun i => ⟨(x i + B).toNat, ?_⟩, ?_⟩
      · have := abs_le.mp (hbd i)
        omega
      · have hx' : OMA.S_mo_137321.latticePoint B
            (fun i => (⟨(x i + B).toNat, by have := abs_le.mp (hbd i); omega⟩ : Fin (2 * B + 1))) = x := by
          funext i
          have := abs_le.mp (hbd i)
          simp only [OMA.S_mo_137321.latticePoint]
          omega
        rw [hx']
        exact hx
  · intro hbdd
    obtain ⟨R, hR⟩ := hbdd.exists_norm_le
    refine ⟨⌈R⌉₊, ?_⟩
    intro x hx i
    calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := norm_le_pi_norm x i
      _ ≤ R := hR x hx
      _ ≤ _ := Nat.le_ceil R
  · intro B U V hUV hUA hVA hb x hx i
    rw [abs_le]
    have h1 := OMA.W230.aux m n A b B U (fun i j => (hUV i j).1) hUA (fun i => (hb i).1) x hx i
    have h2 := OMA.W230.aux2 m n A b B V (fun i j => (hUV i j).2) hVA (fun i => (hb i).2) x hx i
    constructor <;> linarith

