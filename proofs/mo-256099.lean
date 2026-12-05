import OMAStatements.S_mo_256099

namespace OMA.S_mo_256099
open scoped BigOperators

def natFace {A : Type} (μ : A → A → A) (m i : ℕ) (x : ℕ → A) (t : ℕ) : A :=
  if i = m then
    if t = 0 then μ (x m) (x 0) else x t
  else if t < i then x t else if t = i then μ (x t) (x (t + 1)) else x (t + 1)

set_option maxHeartbeats 3000000 in
lemma natFace_pair {A : Type} (μ : A → A → A) (hμ : ∀ a b c, μ (μ a b) c = μ a (μ b c))
    (m i j t : ℕ) (x : ℕ → A) (hij : i ≤ j) (hjm : j ≤ m) (ht : t < m) :
    natFace μ m j (natFace μ (m+1) i x) t = natFace μ m i (natFace μ (m+1) (j+1) x) t := by
  unfold natFace
  repeat' (first | rfl | (solve | omega) | split)
  all_goals simp only [hμ] <;> congr 4 <;> omega

noncomputable def natDiff {A : Type} (μ : A → A → A) (m : ℕ)
    (f : (Fin m → A) → ℂ) (x : ℕ → A) : ℂ :=
  ∑ i : Fin (m+1), (-1 : ℂ)^i.val * f (fun t => natFace μ m i.val x t.val)

lemma natDiff_sq {A : Type} (μ : A → A → A) (hμ : ∀ a b c, μ (μ a b) c = μ a (μ b c))
    (m : ℕ) (f : (Fin m → A) → ℂ) (x : ℕ → A) :
    (∑ i : Fin (m+2), (-1 : ℂ)^i.val * natDiff μ m f (natFace μ (m+1) i.val x)) = 0 := by
  simp only [natDiff, Finset.mul_sum, ← Finset.sum_product']
  let P := Fin (m+2) × Fin (m+1)
  let S : Finset P := Finset.univ.filter (fun ij : P => ij.1.val ≤ ij.2.val)
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (ij.2.succ, Fin.castLT ij.1 (lt_of_le_of_lt (Finset.mem_filter.mp hij).2 ij.2.isLt))
  apply Finset.sum_bij φ
  · intro ij hij
    simp only [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT, not_le] at hij ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨Fin.ext (congrArg (fun p : P => p.2.val) h), Fin.succ_injective _ (congrArg Prod.fst h)⟩
  · rintro ⟨i', j'⟩ hij'
    simp only [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    have hi : i' ≠ 0 := by intro h; subst i'; simp at hij'
    refine ⟨(j'.castSucc, i'.pred hi), ?_, ?_⟩
    · simp only [S, Finset.mem_filter_univ, Fin.val_castSucc, Fin.val_pred]
      omega
    · simp [φ]
  · rintro ⟨i, j⟩ hij
    have hh : i.val ≤ j.val := (Finset.mem_filter.mp hij).2
    have he : (fun t : Fin m => natFace μ m j.val (natFace μ (m+1) i.val x) t.val) =
        (fun t : Fin m => natFace μ m i.val (natFace μ (m+1) (j.val+1) x) t.val) := by
      funext t
      exact natFace_pair μ hμ m i.val j.val t.val x hh (by omega) t.isLt
    dsimp [φ]
    rw [he, pow_succ]
    ring

lemma natFace_inner {A : Type} (μ : A → A → A) (m : ℕ) (x : ℕ → A) (i : Fin m) :
    (fun t : Fin m => natFace μ m i.val x t.val) =
      Function.update (fun t : Fin m => x (i.succ.succAbove t).val) i
        (μ (x i.val) (x (i.val+1))) := by
  funext t
  rcases lt_trichotomy t i with h | rfl | h
  · rw [Function.update_of_ne h.ne, Fin.succAbove_of_castSucc_lt _ _]
    · simp [natFace, Nat.ne_of_lt i.isLt, show t.val < i.val from h]
    · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      exact Nat.lt_succ_of_lt h
  · simp [natFace, Nat.ne_of_lt t.isLt]
  · rw [Function.update_of_ne h.ne', Fin.succAbove_of_le_castSucc _ _ (Nat.succ_le_of_lt h)]
    have ht : i.val < t.val := h
    simp [natFace, Nat.ne_of_lt i.isLt, not_lt_of_ge ht.le, ht.ne']

lemma natFace_last {A : Type} (μ : A → A → A) (m : ℕ) (x : ℕ → A) :
    (fun t : Fin (m+1) => natFace μ (m+1) (m+1) x t.val) =
      Function.update (fun t : Fin (m+1) => x t.val) 0 (μ (x (m+1)) (x 0)) := by
  funext t
  by_cases h : t = 0
  · subst t; simp [natFace]
  · simp [natFace, Function.update_of_ne h, show t.val ≠ 0 from fun h' => h (Fin.ext h')]

lemma natDiff_eq {k : ℕ} (μ : BilinearMultiplication (k+2)) (β : ScalarForm (k+2) (k+1))
    (x : ℕ → Vec (k+2)) : natDiff (fun a b => μ a b) (k+1) β x =
        hochschildCoboundary μ β (fun j => x j.val) := by
  rw [natDiff, Fin.sum_univ_castSucc, hochschildCoboundary]
  simp only [Fin.val_castSucc, Fin.val_last, natFace_inner, natFace_last]
  rfl

lemma det_zero_on_unit {k : ℕ} (μ : BilinearMultiplication (k+2)) (e : Vec (k+2))
    (β : ScalarForm (k+2) (k+1)) (ha : ∀ a b c, μ (μ a b) c = μ a (μ b c))
    (hu : ∀ a, μ e a = a ∧ μ a e = a) (hb : SolvesCoboundaryEquation μ β)
    (y : Fin (k+2) → Vec (k+2)) (hy : y 1 = e) : (Matrix.of y).det = 0 := by
  let mul : Vec (k+2) → Vec (k+2) → Vec (k+2) := fun a b => μ a b
  have hl (a) : mul e a = a := (hu a).1
  have hr (a) : mul a e = a := (hu a).2
  let D : (Fin (k+2) → Vec (k+2)) → ℂ := fun z => (Matrix.of z).det
  let x : ℕ → Vec (k+2) := fun t => if t = 0 then e else if t = k+2 then y 0 else y (Fin.ofNat _ t)
  have x0 : x 0 = e := by simp [x]
  have x1 : x 1 = e := by
    have ht : Fin.ofNat (k+2) 1 = 1 := by
      apply Fin.ext
      simp [Nat.mod_eq_of_lt (show 1 < k+2 by omega)]
    simpa only [x, if_neg (show (1 : ℕ) ≠ 0 by omega), if_neg (show 1 ≠ k+2 by omega), ht] using hy
  have xn : x (k+2) = y 0 := by simp [x]
  have heq (z : ℕ → Vec (k+2)) : natDiff mul (k+1) β z = D (fun j => z j.val) :=
    (natDiff_eq μ β z).trans (hb _)
  have hs := natDiff_sq mul ha (k+1) β x
  simp_rw [heq] at hs
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last, pow_zero, one_mul] at hs
  have h01 : (fun t : Fin (k+2) => natFace mul (k+2) 0 x t.val) =
      fun t : Fin (k+2) => natFace mul (k+2) 1 x t.val := by
    funext t
    have h0 : 0 ≠ k+2 := by omega
    have h1 : 1 ≠ k+2 := by omega
    unfold natFace
    simp only [h0, h1, if_false, Nat.not_lt_zero]
    split_ifs <;> first | omega | rfl | simp_all
  have hz (i : Fin k) : D (fun t => natFace mul (k+2) (i.val+1+1) x t.val) = 0 := by
    change Matrix.detRowAlternating _ = 0
    refine Matrix.detRowAlternating.map_eq_zero_of_eq _ (i := 0) (j := 1) ?_ Fin.zero_ne_one
    change natFace mul (k+2) (i.val+1+1) x 0 = natFace mul (k+2) (i.val+1+1) x 1
    have hi : i.val + 1 + 1 ≠ k+2 := by omega
    simp only [natFace, if_neg hi, if_pos (show 1 < i.val+1+1 by omega),
      if_pos (show 0 < i.val+1+1 by omega), x0, x1]
  have hlast : (fun t : Fin (k+2) => natFace mul (k+2) (k+2) x t.val) = y := by
    funext t
    by_cases ht : t.val = 0
    · have h : t = 0 := Fin.ext ht
      simp [natFace, x0, xn, hr, h]
    · have ht' : t.val ≠ k+2 := Nat.ne_of_lt t.isLt
      simp [natFace, x, ht, ht', Fin.ofNat_eq_cast]
  have hmul : (-1 : ℂ)^(k+2) * D y = 0 := by
    simpa only [h01, hz, hlast, mul_zero, Finset.sum_const_zero, add_zero,
      Nat.zero_add, pow_one, neg_mul, one_mul, add_neg_cancel, zero_add] using hs
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

lemma det_assoc : AssociativeAnswer := by
  intro k _ h
  obtain ⟨μ, e, β, ha, hu, hb⟩ := h
  have h0 : e ≠ 0 := by
    intro he
    have h := (hu (fun _ => 1)).1
    rw [he, map_zero, LinearMap.zero_apply] at h
    exact zero_ne_one (congrFun h 0)
  have hall (c : Fin (k+2)) : (Matrix.updateRow (1 : Matrix (Fin (k+2)) (Fin (k+2)) ℂ) c e).det = 0 := by
    let σ := Equiv.swap (1 : Fin (k+2)) c
    let M := Matrix.updateRow (1 : Matrix (Fin (k+2)) (Fin (k+2)) ℂ) c e
    have hz := det_zero_on_unit μ e β ha hu hb (fun i => M (σ i)) (by simp [M, σ])
    change ((M.submatrix σ id).det) = 0 at hz
    rw [Matrix.det_permute] at hz
    simpa [M] using hz
  apply h0
  funext c
  let I : Matrix (Fin (k+2)) (Fin (k+2)) ℂ := 1
  have he : e = ∑ j : Fin (k+2), e j • I j := by
    funext t
    simp [I, Finset.sum_apply, Pi.smul_apply, Matrix.one_apply]
  have hc := Matrix.det_updateRow_sum I c e
  rw [← he, hall, show I.det = 1 from Matrix.det_one, smul_eq_mul, mul_one] at hc
  exact hc.symm

lemma exp_mul (k : ℕ) (a b : Vec (k + 2)) :
    explicitMultiplication k a b = a 0 • b - b 0 • a := rfl

lemma update_delete {A : Type} {m : ℕ} (x : Fin (m + 1) → A) (i : Fin m) :
    Function.update (fun j => x (i.succ.succAbove j)) i (x i.succ) =
      fun j => x (i.castSucc.succAbove j) := by
  funext j
  rcases lt_trichotomy j i with h | rfl | h
  · rw [Function.update_of_ne h.ne, Fin.succAbove_of_castSucc_lt, Fin.succAbove_of_castSucc_lt]
    all_goals simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; first | exact Nat.lt_succ_of_lt h | exact h
  · simp [Fin.succAbove, Fin.lt_def]
  · rw [Function.update_of_ne h.ne', Fin.succAbove_of_le_castSucc, Fin.succAbove_of_le_castSucc]
    all_goals simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; first | exact Nat.succ_le_of_lt h | exact h.le

lemma exp_beta (k : ℕ) (x : Fin (k + 1) → Vec (k + 2)) :
    explicitBeta k x = (2 : ℂ)⁻¹ * Matrix.det (Matrix.of x |>.submatrix id Fin.succ) := by
  rw [explicitBeta, smul_apply, MultilinearMap.curryLeft_apply]
  change (2 : ℂ)⁻¹ * (Matrix.of (Fin.cons (fun i : Fin (k + 2) => if i = 0 then (1 : ℂ) else 0) x)).det = _
  rw [Matrix.det_succ_row_zero]
  simp [Matrix.of_apply]
  rfl

lemma exp_rotate (k : ℕ) (x : Fin (k + 1) → Vec (k + 2)) :
    explicitBeta k (x ∘ (finRotate (k + 1)).symm) = (-1 : ℂ)^k * explicitBeta k x := by
  rw [exp_beta, exp_beta]
  change (2 : ℂ)⁻¹ * ((Matrix.of x |>.submatrix id Fin.succ).submatrix (finRotate (k + 1)).symm id).det = _
  rw [Matrix.det_permute]
  simp [mul_left_comm]

lemma exp_wrap (k : ℕ) (x : Fin (k + 2) → Vec (k + 2)) :
    Function.update (fun j : Fin (k + 1) => x j.castSucc) 0 (x (Fin.last (k + 1))) =
      (x ∘ Fin.succ) ∘ (finRotate (k + 1)).symm := by
  funext j
  cases j using Fin.cases with
  | zero =>
    have h : (finRotate (k + 1)).symm 0 = Fin.last k := by
      apply (finRotate (k + 1)).injective
      rw [Equiv.apply_symm_apply, finRotate_last]
    rw [Function.update_self]
    change _ = x (((finRotate (k + 1)).symm 0).succ)
    rw [h, Fin.succ_last]
  | succ j =>
    have h : (finRotate (k + 1)).symm j.succ = j.castSucc := by
      apply (finRotate (k + 1)).injective
      rw [Equiv.apply_symm_apply]
      exact (finRotate_of_lt j.isLt).symm
    rw [Function.update_of_ne (Fin.succ_ne_zero _)]
    change _ = x (((finRotate (k + 1)).symm j.succ).succ)
    rw [h, Fin.succ_castSucc]

lemma mul_update {n m : ℕ} (β : ScalarForm (n+1) m) (x : Fin m → Vec (n+1)) (i : Fin m) (a b : Vec (n+1)) :
    β (Function.update x i (a 0 • b - b 0 • a)) =
      a 0 * β (Function.update x i b) - b 0 * β (Function.update x i a) := by
  rw [sub_eq_add_neg, ← neg_smul, β.map_update_add, β.map_update_smul, β.map_update_smul]
  simp [sub_eq_add_neg]

lemma det_nonassoc : NonassociativeAnswer := by
  intro k x
  let B : Fin (k + 2) → ℂ := fun j => (-1 : ℂ)^j.val * x j 0 * explicitBeta k (x ∘ j.succAbove)
  have hterm (i : Fin (k + 1)) : (-1 : ℂ)^i.val * explicitBeta k
      (Function.update (fun j => x (i.succ.succAbove j)) i (explicitMultiplication k (x i.castSucc) (x i.succ))) =
       B i.castSucc + B i.succ := by
    rw [exp_mul, mul_update, update_delete]
    have h : Function.update (fun j => x (i.succ.succAbove j)) i (x i.castSucc) = x ∘ i.succ.succAbove := by
      apply Function.update_eq_self_iff.mpr
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp)]
    rw [h]
    dsimp [B, Function.comp_def]
    rw [pow_succ]
    ring
  have hwrap : (-1 : ℂ)^(k + 1) * explicitBeta k
      (Function.update (fun j : Fin (k + 1) => x j.castSucc) 0 (explicitMultiplication k (x (Fin.last (k + 1))) (x 0))) =
        B (Fin.last (k + 1)) + B 0 := by
    rw [exp_mul, mul_update, exp_wrap, exp_rotate]
    have h : Function.update (fun j : Fin (k + 1) => x j.castSucc) 0 (x 0) = x ∘ Fin.castSucc := by
      apply Function.update_eq_self_iff.mpr
      simp
    rw [h]
    simp only [B, Fin.val_last, Fin.succAbove_last, Fin.val_zero, pow_zero, one_mul]
    rw [show (0 : Fin (k+2)).succAbove = Fin.succ from funext Fin.zero_succAbove]
    have hp : (-1 : ℂ)^k * (-1 : ℂ)^k = 1 := by rw [← mul_pow]; simp
    rw [pow_succ]
    linear_combination (x 0 0 * explicitBeta k (x ∘ Fin.succ)) * hp
  unfold hochschildCoboundary
  simp_rw [hterm, hwrap]
  rw [Finset.sum_add_distrib, ← add_assoc]
  have h₁ := Fin.sum_univ_castSucc B
  have h₂ := Fin.sum_univ_succ B
  calc
    _ = 2 * ∑ j, B j := by linear_combination -h₁ - h₂
    _ = _ := by
      rw [Matrix.det_succ_column_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [B]
      rw [exp_beta, Matrix.of_apply]
      change 2 * ((-1 : ℂ)^i.val * x i 0 * ((2 : ℂ)⁻¹ * (Matrix.of x |>.submatrix i.succAbove Fin.succ).det)) = _
      ring

end OMA.S_mo_256099

theorem OMA.solution : type_of% @OMA.S_mo_256099.main := by
  exact ⟨OMA.S_mo_256099.det_assoc, OMA.S_mo_256099.det_nonassoc⟩
