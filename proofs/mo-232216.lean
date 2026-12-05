import OMAStatements.S_mo_232216

open Matrix Kronecker
open scoped BigOperators

namespace OMA

lemma reindex_herm {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (e : n ≃ m) {A : Matrix n n ℂ} (h : A.IsHermitian) :
    (Matrix.reindexAlgEquiv ℂ ℂ e A).IsHermitian := by
  change (Matrix.reindex e e A)ᴴ = Matrix.reindex e e A
  ext i j
  exact congr_fun (congr_fun h (e.symm i)) (e.symm j)

lemma kron_herm {n m : Type} {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  change (A ⊗ₖ B)ᴴ = A ⊗ₖ B
  rw [Matrix.conjTranspose_kronecker, hA.eq, hB.eq]

@[local simp] lemma kron_neg_left {n m : Type} (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext i j
  simp

@[local simp] lemma kron_neg_right {n m : Type} (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext i j
  simp

def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

lemma pauliX_herm : pauliX.IsHermitian := by
  change pauliXᴴ = pauliX
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX]

lemma pauliZ_herm : pauliZ.IsHermitian := by
  change pauliZᴴ = pauliZ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ]

lemma pauliX_sq : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

lemma pauli_anti : pauliX * pauliZ = -(pauliZ * pauliX) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two]

lemma cliffords (k : ℕ) : ∃ (N : ℕ) (A : Fin k → Matrix (Fin N) (Fin N) ℂ),
    0 < N ∧ (∀ i, (A i).IsHermitian) ∧ (∀ i, A i * A i = 1) ∧
      ∀ i j, i ≠ j → A i * A j = -(A j * A i) := by
  classical
  induction k with
  | zero => exact ⟨1, Fin.elim0, by decide, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨N, A, hN, hH, hS, hA⟩ := ih
    let B : Fin (k+1) → Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℂ :=
      Fin.cases (pauliX ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) (fun i => pauliZ ⊗ₖ A i)
    let E := Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin (Fin 2 × Fin N))
    refine ⟨_, fun i => E (B i), Fintype.card_pos_iff.mpr ⟨0, ⟨0, hN⟩⟩, ?_, ?_, ?_⟩
    · intro i
      apply reindex_herm
      refine Fin.cases ?_ (fun j => ?_) i
      · exact kron_herm pauliX_herm Matrix.isHermitian_one
      · exact kron_herm pauliZ_herm (hH j)
    · intro i
      rw [← map_mul, ← map_one E]
      congr 1
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [B, ← Matrix.mul_kronecker_mul, pauliX_sq]
      · simp [B, ← Matrix.mul_kronecker_mul, pauliZ_sq, hS]
    · have aux : ∀ i j, i ≠ j → B i * B j = -(B j * B i) := by
        intro i j
        refine Fin.cases (Fin.cases ?_ (fun l => ?_) j) (fun l => Fin.cases ?_ (fun r => ?_) j) i
        · simp
        · intro _
          simp [B, ← Matrix.mul_kronecker_mul, pauli_anti]
        · intro _
          simp [B, ← Matrix.mul_kronecker_mul, pauli_anti]
        · intro h
          have h' : l ≠ r := fun hh => h (congrArg Fin.succ hh)
          simp [B, ← Matrix.mul_kronecker_mul, hA l r h']
      intro i j hij
      rw [← map_mul, ← map_mul, ← map_neg, aux i j hij]

lemma splitsum {n : Type} [DecidableEq n] {k : ℕ} (A : Fin k → Matrix n n ℂ) (c : Fin (k+k) → ℂ) :
    (∑ i : Fin (k+k), c i •
      Sum.elim (fun j => A j ⊗ₖ (1 : Matrix n n ℂ)) (fun j => (1 : Matrix n n ℂ) ⊗ₖ A j) (finSumFinEquiv.symm i)) =
      ((∑ i : Fin k, c (finSumFinEquiv (Sum.inl i)) • A i) ⊗ₖ (1 : Matrix n n ℂ)) +
      ((1 : Matrix n n ℂ) ⊗ₖ ∑ i : Fin k, c (finSumFinEquiv (Sum.inr i)) • A i) := by
  let f : Fin (k+k) → Matrix (n × n) (n × n) ℂ := fun i => c i •
      Sum.elim (fun j => A j ⊗ₖ (1 : Matrix n n ℂ)) (fun j => (1 : Matrix n n ℂ) ⊗ₖ A j) (finSumFinEquiv.symm i)
  change (∑ i, f i) = _
  rw [← Equiv.sum_comp finSumFinEquiv f, Fintype.sum_sum_type]
  let L : Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ := (Matrix.kroneckerBilinear (R := ℂ) (α := ℂ)).flip (1 : Matrix n n ℂ)
  let R : Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ := (Matrix.kroneckerBilinear (R := ℂ) (α := ℂ)) (1 : Matrix n n ℂ)
  change (∑ i : Fin k, f (finSumFinEquiv (Sum.inl i))) + (∑ i : Fin k, f (finSumFinEquiv (Sum.inr i))) = L _ + R _
  rw [map_sum, map_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> rw [map_smul] <;>
    simp only [f, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] <;> rfl

section
variable {n : Type} [Fintype n]

lemma rank_add_le_card {A B : Matrix n n ℂ} (h : B * A = 0) :
    A.rank + B.rank ≤ Fintype.card n := by
  have hh : A.mulVecLin.range ≤ B.mulVecLin.ker := by
    rintro v ⟨u, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_zero]
    rfl
  have hle := Submodule.finrank_mono hh
  have hs := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  change A.rank ≤ _ at hle
  change B.rank + _ = _ at hs
  rw [Module.finrank_fintype_fun_eq_card] at hs
  omega

lemma rank_conj_le {A B G : Matrix n n ℂ} (h : A = G * B * G) : A.rank ≤ B.rank := by
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

lemma prod_vanish {X Y : Matrix n n ℂ} (hxy : X * Y = Y * X) (heq : X * X = Y * Y) :
    (X - Y) * (X + Y) = 0 := by
  rw [sub_mul, mul_add, mul_add, hxy, heq, add_comm (Y * Y), sub_self]

variable [DecidableEq n]

lemma grade_conj {X Y G : Matrix n n ℂ} (hx : G * X = X * G) (hy : G * Y = -(Y * G))
    (hg : G * G = 1) : X + Y = G * (X - Y) * G := by
  rw [mul_sub, sub_mul, hx, hy, neg_mul, mul_assoc X, mul_assoc Y, hg, mul_one, mul_one, sub_neg_eq_add]

lemma inv_spectrum [Nonempty n] {A : Matrix n n ℂ} (hA : A * A = 1) :
    ∀ z ∈ spectrum ℂ A, (1 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := by
  intro z hz
  have hm : z ^ 2 ∈ spectrum ℂ (A ^ 2) := spectrum.pow_mem_pow A 2 hz
  rw [pow_two, hA, spectrum.one_eq, Set.mem_singleton_iff] at hm
  rcases (sq_eq_sq_iff_eq_or_eq_neg (a := z) (b := 1)).mp (by simpa using hm) with e | e <;> simp [e]

lemma rank_scaled (r : ℂ) (A : Matrix n n ℂ) : (r • A).rank ≤ A.rank := by
  have eq : r • A = (r • (1 : Matrix n n ℂ)) * A := by rw [smul_mul_assoc, one_mul]
  rw [eq]
  exact Matrix.rank_mul_le_right _ _

lemma sum_square {k : ℕ} (A : Fin k → Matrix n n ℂ) (c : Fin k → ℂ)
    (hc : ∀ i, c i * c i = 1) (hA : ∀ i, A i * A i = 1)
    (hanti : ∀ i j, i ≠ j → A i * A j = -(A j * A i)) (s : Finset (Fin k)) :
    (∑ i ∈ s, c i • A i) * (∑ i ∈ s, c i • A i) = s.card • (1 : Matrix n n ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, mul_add, mul_add, ih,
      smul_mul_assoc, mul_smul_comm, smul_smul, hc, hA, one_smul]
    have cross : (c i • A i) * (∑ j ∈ s, c j • A j) = -((∑ j ∈ s, c j • A j) * (c i • A i)) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hanti i j (ne_of_mem_of_not_mem hj hi).symm, smul_neg, mul_comm (c i) (c j)]
    rw [cross, add_nsmul, one_nsmul]
    abel
end

lemma sum_grade {n : Type} [Fintype n] {k : ℕ} (A : Fin k → Matrix n n ℂ) (c : Fin k → ℂ) (G : Matrix n n ℂ)
    (hg : ∀ i, G * A i = -(A i * G)) (s : Finset (Fin k)) :
    G * (∑ i ∈ s, c i • A i) = -((∑ i ∈ s, c i • A i) * G) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp [hg]

open S_mo_232216

lemma smallCount_rank {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) {d : ℝ} (hd : 0 < d) :
    N ≤ A.rank + smallCount A d := by
  have h : A.mulVecLin.ker ≤ ⨆ z : {w : ℂ // ‖w‖ < d}, Module.End.eigenspace (Matrix.toLin' A) z.val := by
    let z : {w : ℂ // ‖w‖ < d} := ⟨0, by simpa using hd⟩
    rw [← Matrix.toLin'_apply' A]
    have hz := le_iSup (fun z : {w : ℂ // ‖w‖ < d} => Module.End.eigenspace (Matrix.toLin' A) z.val) z
    simpa only [show z.val = 0 from rfl, Module.End.eigenspace_zero] using hz
  have hl := Submodule.finrank_mono h
  change _ ≤ smallCount A d at hl
  have he := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  change A.rank + _ = _ at he
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at he
  omega

lemma bad_family (k : ℕ) : ∃ (N : ℕ) (M : Fin (k+k) → Matrix (Fin N) (Fin N) ℂ),
    0 < N ∧ (∀ i, (M i).IsHermitian) ∧ (∀ i, M i * M i = 1) ∧
      ∀ s, (signedSum M s).rank + (signedSum M s).rank ≤ N := by
  classical
  obtain ⟨n, A, hn, hH, hS, hA⟩ := cliffords (k+1)
  let I : Matrix (Fin n) (Fin n) ℂ := 1
  let B : Fin k → Matrix (Fin n) (Fin n) ℂ := fun i => A i.succ
  let C : Fin (k+k) → Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
    fun i => Sum.elim (fun j => B j ⊗ₖ I) (fun j => I ⊗ₖ B j) (finSumFinEquiv.symm i)
  let E := Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin (Fin n × Fin n))
  refine ⟨_, fun i => E (C i), Fintype.card_pos_iff.mpr ⟨⟨0, hn⟩, ⟨0, hn⟩⟩, ?_, ?_, ?_⟩
  · intro i
    apply reindex_herm
    change (Sum.elim (fun j => B j ⊗ₖ I) (fun j => I ⊗ₖ B j) (finSumFinEquiv.symm i)).IsHermitian
    cases finSumFinEquiv.symm i with
    | inl j => exact kron_herm (hH j.succ) Matrix.isHermitian_one
    | inr j => exact kron_herm Matrix.isHermitian_one (hH j.succ)
  · intro i
    rw [← map_mul, ← map_one E]
    congr 1
    unfold C
    cases finSumFinEquiv.symm i <;> simp [I, B, ← Matrix.mul_kronecker_mul, hS]
  · intro s
    let c : Fin (k+k) → ℂ := fun i => if s i = true then 1 else -1
    let u : Fin k → ℂ := fun i => c (finSumFinEquiv (Sum.inl i))
    let v : Fin k → ℂ := fun i => c (finSumFinEquiv (Sum.inr i))
    let S := ∑ i, u i • B i
    let T := ∑ i, v i • B i
    let X := S ⊗ₖ I
    let Y := I ⊗ₖ T
    let G := I ⊗ₖ A 0
    have hc : ∀ i, c i * c i = 1 := by intro i; cases h : s i <;> simp [c, h]
    have hanti : ∀ i j, i ≠ j → B i * B j = -(B j * B i) :=
      fun i j hij => hA i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
    have hs : S * S = k • I := by
      simpa only [Finset.card_univ, Fintype.card_fin] using sum_square B u (fun i => hc _) (fun i => hS i.succ) hanti Finset.univ
    have ht : T * T = k • I := by
      simpa only [Finset.card_univ, Fintype.card_fin] using sum_square B v (fun i => hc _) (fun i => hS i.succ) hanti Finset.univ
    have hxy : X * Y = Y * X := by simp [X, Y, I, ← Matrix.mul_kronecker_mul]
    have heq : X * X = Y * Y := by
      dsimp only [X, Y]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hs, ht,
        show I * I = I by simp [I], Matrix.smul_kronecker, Matrix.kronecker_smul]
    have hTx : A 0 * T = -(T * A 0) :=
      sum_grade B v (A 0) (fun i => hA 0 i.succ (Fin.succ_ne_zero i).symm) Finset.univ
    have hgx : G * X = X * G := by simp [G, X, I, ← Matrix.mul_kronecker_mul]
    have hgy : G * Y = -(Y * G) := by simp [G, Y, I, ← Matrix.mul_kronecker_mul, hTx]
    have hgg : G * G = 1 := by simp [G, I, ← Matrix.mul_kronecker_mul, hS]
    have hz : E (X - Y) * E (X + Y) = 0 := by rw [← map_mul, prod_vanish hxy heq, map_zero]
    have hg : E (X + Y) = E G * E (X - Y) * E G := by rw [← map_mul, ← map_mul, ← grade_conj hgx hgy hgg]
    have hr := rank_add_le_card hz
    have hle := rank_conj_le hg
    have he : signedSum (fun i => E (C i)) s = (Real.sqrt ((k+k : ℕ) : ℝ) : ℂ)⁻¹ • E (X + Y) := by
      unfold signedSum
      congr 1
      calc
        _ = ∑ i, c i • E (C i) := by
          apply Finset.sum_congr rfl
          intro i hi
          cases h : s i <;> simp [c, h]
        _ = E (∑ i, c i • C i) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => (map_smul E (c i) (C i)).symm
        _ = _ := congrArg E (splitsum B c)
    have hbound := rank_scaled (Real.sqrt ((k+k : ℕ) : ℝ) : ℂ)⁻¹ (E (X+Y))
    rw [← he] at hbound
    rw [Fintype.card_fin] at hr
    omega

end OMA

open OMA OMA.S_mo_232216

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232216.main) := by
  classical
  intro h
  obtain ⟨d, hd, k₀, h₀⟩ := h 1 (by norm_num) (1/4) (1/2) (by norm_num) (by norm_num)
  let k := k₀ + 1
  obtain ⟨N, M, hN, hH, hS, hR⟩ := bad_family k
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hp := h₀ (k+k) (by dsimp [k]; omega) (by dsimp [k]; omega) N hN M hH (fun i => inv_spectrum (hS i))
  let Good : Set (Fin (k+k) → Bool) := {s | (smallCount (signedSum M s) d : ℝ) ≤ (1/4 : ℝ) * N}
  have no : Good = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    change (smallCount (signedSum M s) d : ℝ) ≤ (1/4 : ℝ) * N at hs
    have hr := smallCount_rank (signedSum M s) hd
    have hq := hR s
    have hrr : (N : ℝ) ≤ ((signedSum M s).rank : ℝ) + (smallCount (signedSum M s) d : ℝ) := by exact_mod_cast hr
    have hqr : ((signedSum M s).rank : ℝ) + ((signedSum M s).rank : ℝ) ≤ (N : ℝ) := by exact_mod_cast hq
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    linarith
  change (1 - 1/2 : ℝ) * (2 : ℝ) ^ (k+k) ≤ (Good.ncard : ℝ) at hp
  rw [no, Set.ncard_empty, Nat.cast_zero] at hp
  have hpos : 0 < (1 - 1/2 : ℝ) * (2 : ℝ) ^ (k+k) := by positivity
  exact (not_lt_of_ge hp) hpos
