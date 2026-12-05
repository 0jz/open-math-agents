import OMAStatements.S_arxiv_2210_14883

namespace OMA.S_arxiv_2210_14883

open scoped Kronecker

section MatrixMaps

variable {K : Type*} [Field K] {n : ℕ}

lemma lift12_form (a : Mat2 K n) :
    e12 a = Matrix.reindexRingEquiv K (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))
      (a ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) := by
  ext i j
  rfl

noncomputable def lift12 : Mat2 K n →* Mat3 K n where
  toFun := e12
  map_one' := by
    change e12 (1 : Mat2 K n) = 1
    rw [lift12_form, Matrix.one_kronecker_one, map_one]
  map_mul' a b := by
    change e12 (a * b) = e12 a * e12 b
    simp only [lift12_form, ← map_mul, ← Matrix.mul_kronecker_mul, mul_one]

noncomputable def lift23 : Mat2 K n →* Mat3 K n where
  toFun := e23
  map_one' := by
    change (1 : Matrix (Fin n) (Fin n) K) ⊗ₖ (1 : Mat2 K n) = 1
    exact Matrix.one_kronecker_one
  map_mul' a b := by
    let I : Matrix (Fin n) (Fin n) K := 1
    change I ⊗ₖ (a * b) = (I ⊗ₖ a) * (I ⊗ₖ b)
    rw [← Matrix.mul_kronecker_mul, show I * I = I by exact one_mul _]

end MatrixMaps

section Algebra

variable {M R : Type*} [Monoid M] [Ring R] (f g : M →* R)

def baxDiff (u w v : M) : R := f u * g w * f v - g v * f w * g u

@[local simp] lemma mapped_inv_right (u : Mˣ) : f ↑u * f ↑(u⁻¹) = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

@[local simp] lemma mapped_inv_left (u : Mˣ) : f ↑(u⁻¹) * f ↑u = 1 := by
  simpa only [inv_inv] using mapped_inv_right f u⁻¹

@[local simp] lemma mapped_inv_assoc (u : Mˣ) (a : R) : f ↑u * (f ↑(u⁻¹) * a) = a := by
  rw [← mul_assoc, mapped_inv_right, one_mul]

lemma bax_inv_first (u w v : Mˣ) :
    baxDiff f g ↑u ↑w ↑v * g ↑(u⁻¹) + f ↑u * baxDiff f g ↑(u⁻¹) ↑v ↑w = 0 := by
  simp [baxDiff, sub_mul, mul_sub, mul_assoc] <;> abel

lemma bax_inv_last (u w v : Mˣ) :
    baxDiff f g ↑u ↑w ↑v * f ↑(v⁻¹) + g ↑v * baxDiff f g ↑w ↑u ↑(v⁻¹) = 0 := by
  simp [baxDiff, sub_mul, mul_sub, mul_assoc] <;> abel

lemma bax_cancel (a b : R) (x y : Rˣ) (h : a * ↑y + ↑x * b = 0) : a = 0 ↔ b = 0 := by
  constructor
  · intro ha
    have hh : (x : R) * b = 0 := by simpa [ha] using h
    simpa [← mul_assoc] using congrArg (fun z : R => (↑(x⁻¹) : R) * z) hh
  · intro hb
    have hh : a * (y : R) = 0 := by simpa [hb] using h
    simpa [mul_assoc] using congrArg (fun z : R => z * (↑(y⁻¹) : R)) hh

lemma bax_rotate_first (u w v : Mˣ) :
    baxDiff f g ↑u ↑w ↑v = 0 ↔ baxDiff f g ↑(u⁻¹) ↑v ↑w = 0 :=
  bax_cancel _ _ (Units.map f u) (Units.map g u⁻¹) (bax_inv_first f g u w v)

lemma bax_rotate_last (u w v : Mˣ) :
    baxDiff f g ↑u ↑w ↑v = 0 ↔ baxDiff f g ↑w ↑u ↑(v⁻¹) = 0 :=
  bax_cancel _ _ (Units.map g v) (Units.map f v⁻¹) (bax_inv_last f g u w v)

lemma bax_identities (u : Mˣ) :
    baxDiff f g 1 ↑u ↑u = 0 ∧ baxDiff f g ↑u ↑u 1 = 0 ∧
    baxDiff f g ↑u 1 ↑(u⁻¹) = 0 ∧ baxDiff f g ↑(u⁻¹) 1 ↑u = 0 := by
  simp [baxDiff]

end Algebra

end OMA.S_arxiv_2210_14883

open OMA.S_arxiv_2210_14883

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14883.main := by
  intro K _ n u v w
  let f : Mat2 K n →* Mat3 K n := lift12
  let g : Mat2 K n →* Mat3 K n := lift23
  have hA := bax_rotate_last f g u w v
  have hB := bax_rotate_first f g u w v
  have hAB := hA.trans (bax_rotate_first f g w u v⁻¹)
  have hBA := hB.trans (bax_rotate_last f g u⁻¹ v w)
  have hABA := hAB.trans (bax_rotate_last f g w⁻¹ v⁻¹ u)
  exact ⟨⟨bax_inv_first f g u w v, bax_inv_last f g u w v⟩,
    hA, hB, hABA, hBA, hAB, bax_identities f g u⟩