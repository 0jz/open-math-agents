import OMAStatements.S_mo_212657

open Matrix

namespace OMA.S_mo_212657

variable {n1 n2 : ℕ}

lemma lap_mulVec_inl (S : Matrix (Fin n1) (Fin n2) ℝ)
    (x : Fin n1 ⊕ Fin n2 → ℝ) (i : Fin n1) :
    (lap S *ᵥ x) (Sum.inl i) = ∑ j, S i j * (x (Sum.inl i) - x (Sum.inr j)) := by
  change (lap S (Sum.inl i) ⬝ᵥ x) = _
  rw [Matrix.dotProduct_block]
  change (Matrix.diagonal (fun i => ∑ j, S i j) *ᵥ (x ∘ Sum.inl)) i +
    ((-S) *ᵥ (x ∘ Sum.inr)) i = _
  rw [Matrix.mulVec_diagonal]
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.neg_apply, neg_mul,
    Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [sub_eq_add_neg]

lemma lap_mulVec_inr (S : Matrix (Fin n1) (Fin n2) ℝ)
    (x : Fin n1 ⊕ Fin n2 → ℝ) (j : Fin n2) :
    (lap S *ᵥ x) (Sum.inr j) = ∑ i, S i j * (x (Sum.inr j) - x (Sum.inl i)) := by
  change (lap S (Sum.inr j) ⬝ᵥ x) = _
  rw [Matrix.dotProduct_block]
  change ((-Sᵀ) *ᵥ (x ∘ Sum.inl)) j +
    (Matrix.diagonal (fun j => ∑ i, S i j) *ᵥ (x ∘ Sum.inr)) j = _
  rw [Matrix.mulVec_diagonal]
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.neg_apply,
    Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_mul]
  rw [sub_eq_add_neg, add_comm]

lemma lap_energy (S : Matrix (Fin n1) (Fin n2) ℝ) (x : Fin n1 ⊕ Fin n2 → ℝ) :
    x ⬝ᵥ (lap S *ᵥ x) = ∑ i, ∑ j, S i j * (x (Sum.inl i) - x (Sum.inr j)) ^ 2 := by
  simp only [dotProduct, Fintype.sum_sum_type, lap_mulVec_inl, lap_mulVec_inr, Finset.mul_sum]
  have hswap :
      (∑ j, ∑ i, x (Sum.inr j) * (S i j * (x (Sum.inr j) - x (Sum.inl i)))) =
      ∑ i, ∑ j, x (Sum.inr j) * (S i j * (x (Sum.inr j) - x (Sum.inl i))) :=
    Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma scaled_J_mulVec (x : Fin n1 ⊕ Fin n2 → ℝ) (c : ℝ) (u : Fin n1 ⊕ Fin n2) :
    ((c • J n1 n2) *ᵥ x) u = c * ∑ v, x v := by
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, J, Matrix.of_apply, smul_eq_mul,
    mul_one, Finset.mul_sum]

lemma shifted_lap_isUnit_det (S : Matrix (Fin n1) (Fin n2) ℝ)
    (hS : ∀ i j, 0 < S i j) (hn1 : 0 < n1) (hn2 : 0 < n2) :
    IsUnit (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2).det := by
  let c : ℝ := 1 / (n1 + n2 : ℝ)
  let M := lap S + c • J n1 n2
  change IsUnit M.det
  have hn : 0 < (n1 + n2 : ℝ) := by
    have h : 0 < n1 + n2 := by omega
    exact_mod_cast h
  have hc : 0 < c := one_div_pos.mpr hn
  apply isUnit_iff_ne_zero.mpr
  intro hdet
  obtain ⟨x, hx, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hJenergy : x ⬝ᵥ ((c • J n1 n2) *ᵥ x) = c * (∑ u, x u) ^ 2 := by
    simp only [dotProduct, scaled_J_mulVec, ← Finset.sum_mul]
    ring
  have henergy :
      (∑ i, ∑ j, S i j * (x (Sum.inl i) - x (Sum.inr j)) ^ 2) +
        c * (∑ u, x u) ^ 2 = 0 := by
    calc
      _ = x ⬝ᵥ (M *ᵥ x) := by
        change _ = x ⬝ᵥ ((lap S + c • J n1 n2) *ᵥ x)
        rw [Matrix.add_mulVec, dotProduct_add, lap_energy, hJenergy]
      _ = 0 := by simp [hMx]
  have hterm (i : Fin n1) (j : Fin n2) :
      0 ≤ S i j * (x (Sum.inl i) - x (Sum.inr j)) ^ 2 :=
    mul_nonneg (hS i j).le (sq_nonneg _)
  have hrow (i : Fin n1) :
      0 ≤ ∑ j, S i j * (x (Sum.inl i) - x (Sum.inr j)) ^ 2 :=
    Finset.sum_nonneg fun j _ => hterm i j
  have htotal : 0 ≤ ∑ i, ∑ j, S i j * (x (Sum.inl i) - x (Sum.inr j)) ^ 2 :=
    Finset.sum_nonneg fun i _ => hrow i
  have htotal_zero : (∑ i, ∑ j, S i j * (x (Sum.inl i) - x (Sum.inr j)) ^ 2) = 0 := by
    have h : 0 ≤ c * (∑ u, x u) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    linarith
  have hsum : (∑ u, x u) = 0 := by
    have h : c * (∑ u, x u) ^ 2 = 0 := by linarith
    have hsq := (mul_eq_zero.mp h).resolve_left hc.ne'
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hsq
  have hedge (i : Fin n1) (j : Fin n2) : x (Sum.inl i) = x (Sum.inr j) := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hrow i)).mp
      htotal_zero i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm i j)).mp
      hi j (Finset.mem_univ j)
    have hsq := (mul_eq_zero.mp hj).resolve_left (hS i j).ne'
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hsq)
  let i0 : Fin n1 := ⟨0, hn1⟩
  let j0 : Fin n2 := ⟨0, hn2⟩
  have hconstant (u : Fin n1 ⊕ Fin n2) : x u = x (Sum.inl i0) := by
    cases u with
    | inl i => exact (hedge i j0).trans (hedge i0 j0).symm
    | inr j => exact (hedge i0 j).symm
  have hscalar : (n1 + n2 : ℝ) * x (Sum.inl i0) = 0 := by
    simpa only [hconstant, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add] using hsum
  apply hx
  funext u
  exact (hconstant u).trans ((mul_eq_zero.mp hscalar).resolve_left hn.ne')

lemma Ldag_mulVec_one_eq_zero (S : Matrix (Fin n1) (Fin n2) ℝ)
    (hn : (n1 + n2 : ℝ) ≠ 0)
    (hdet : IsUnit (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2).det) :
    Ldag S *ᵥ (1 : Fin n1 ⊕ Fin n2 → ℝ) = 0 := by
  let B := (1 / (n1 + n2 : ℝ)) • J n1 n2
  let M := lap S + B
  have hJ : B *ᵥ (1 : Fin n1 ⊕ Fin n2 → ℝ) = 1 := by
    funext u
    change (((1 / (n1 + n2 : ℝ)) • J n1 n2) *ᵥ (1 : Fin n1 ⊕ Fin n2 → ℝ)) u = _
    rw [scaled_J_mulVec]
    simp [Fintype.card_sum, Nat.cast_add, hn]
  have hL : lap S *ᵥ (1 : Fin n1 ⊕ Fin n2 → ℝ) = 0 := by
    funext u
    cases u <;> simp [lap_mulVec_inl, lap_mulVec_inr]
  have hM : M *ᵥ (1 : Fin n1 ⊕ Fin n2 → ℝ) = 1 := by
    change (lap S + B) *ᵥ _ = _
    rw [Matrix.add_mulVec, hL, hJ, zero_add]
  have hInv : M⁻¹ *ᵥ (1 : Fin n1 ⊕ Fin n2 → ℝ) = 1 := by
    calc
      _ = M⁻¹ *ᵥ (M *ᵥ (1 : Fin n1 ⊕ Fin n2 → ℝ)) := congrArg (fun x => M⁻¹ *ᵥ x) hM.symm
      _ = 1 := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  change (M⁻¹ - B) *ᵥ (1 : Fin n1 ⊕ Fin n2 → ℝ) = 0
  rw [Matrix.sub_mulVec, hInv, hJ, sub_self]

lemma eq_of_centered_resistance {V : Type*} [Fintype V] [Nonempty V]
    {A B : Matrix V V ℝ} (hA : A *ᵥ (1 : V → ℝ) = 0) (hB : B *ᵥ (1 : V → ℝ) = 0)
    (hr : ∀ u v, A u u + A v v - 2 * A u v = B u u + B v v - 2 * B u v) : A = B := by
  let D := A - B
  have hD : D *ᵥ (1 : V → ℝ) = 0 := by
    change (A - B) *ᵥ _ = _
    rw [Matrix.sub_mulVec, hA, hB, sub_self]
  have hsum (u : V) : (∑ v, D u v) = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hD u
  have hentry (u v : V) : 2 * D u v = D u u + D v v := by
    simp only [D, Matrix.sub_apply]
    linarith [hr u v]
  have hdiag (u : V) : (Fintype.card V : ℝ) * D u u + ∑ v, D v v = 0 := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => hentry u v)
    rw [← Finset.mul_sum, hsum u, mul_zero, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at h
    exact h.symm
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  have hconstant (u v : V) : D u u = D v v := by
    apply mul_left_cancel₀ hn.ne'
    linarith [hdiag u, hdiag v]
  have hzero (u : V) : D u u = 0 := by
    have ht : (∑ v, D v v) = (Fintype.card V : ℝ) * D u u := by
      simp only [fun v => hconstant v u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := hdiag u
    rw [ht, ← two_mul, ← mul_assoc] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  ext u v
  have h := hentry u v
  rw [hzero u, hzero v, add_zero] at h
  change A u v = B u v
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))

end OMA.S_mo_212657

open OMA.S_mo_212657

theorem OMA.solution : type_of% @OMA.S_mo_212657.main := by
  intro n1 n2 S S' hS hS' hr
  by_cases he1 : n1 = 0
  · subst n1
    ext i j
    exact Fin.elim0 i
  by_cases he2 : n2 = 0
  · subst n2
    ext i j
    exact Fin.elim0 j
  have hn1 : 0 < n1 := Nat.pos_of_ne_zero he1
  have hn2 : 0 < n2 := Nat.pos_of_ne_zero he2
  have hn : (n1 + n2 : ℝ) ≠ 0 := by
    have h : n1 + n2 ≠ 0 := by omega
    exact_mod_cast h
  let : Nonempty (Fin n1 ⊕ Fin n2) := ⟨Sum.inl ⟨0, hn1⟩⟩
  have hd := shifted_lap_isUnit_det S hS hn1 hn2
  have hd' := shifted_lap_isUnit_det S' hS' hn1 hn2
  have hLdag : Ldag S = Ldag S' :=
    eq_of_centered_resistance (Ldag_mulVec_one_eq_zero S hn hd)
      (Ldag_mulVec_one_eq_zero S' hn hd') hr
  have hInv := congrArg
    (fun A : Matrix (Fin n1 ⊕ Fin n2) (Fin n1 ⊕ Fin n2) ℝ =>
      A + (1 / (n1 + n2 : ℝ)) • J n1 n2) hLdag
  simp only [Ldag, sub_add_cancel] at hInv
  have hM := congrArg (fun A : Matrix (Fin n1 ⊕ Fin n2) (Fin n1 ⊕ Fin n2) ℝ => A⁻¹) hInv
  simp only [Matrix.nonsing_inv_nonsing_inv _ hd, Matrix.nonsing_inv_nonsing_inv _ hd'] at hM
  ext i j
  have h := congrArg (fun A : Matrix (Fin n1 ⊕ Fin n2) (Fin n1 ⊕ Fin n2) ℝ =>
    A (Sum.inl i) (Sum.inr j)) hM
  simpa [lap] using h
