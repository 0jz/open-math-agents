import OMAStatements.S_mo_191964
import Mathlib

namespace OMA.W250

noncomputable def NN {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => ∑ j, A i j) - A + Matrix.diagonal e - t • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem NN_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ) (t : ℝ)
    (y : Fin n → ℝ) (i : Fin n) :
    (Matrix.mulVec (NN A e t) y) i = ∑ j, A i j * (y i - y j) + (e i - t) * y i := by
  unfold NN
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem NN_min {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (e : Fin n → ℝ) (t : ℝ) (y : Fin n → ℝ) :
    ∃ i, (∀ j, y i ≤ y j) ∧ (Matrix.mulVec (NN A e t) y) i ≤ (e i - t) * y i := by
  obtain ⟨i, hi⟩ := Finite.exists_min y
  refine ⟨i, hi, ?_⟩
  rw [NN_apply]
  have : ∑ j, A i j * (y i - y j) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    apply mul_nonpos_of_nonneg_of_nonpos
    · rcases hA i j with h | h <;> norm_num [h]
    · linarith [hi j]
  linarith

theorem NN_max {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (e : Fin n → ℝ) (t : ℝ) (y : Fin n → ℝ) :
    ∃ i, (∀ j, y j ≤ y i) ∧ (e i - t) * y i ≤ (Matrix.mulVec (NN A e t) y) i := by
  obtain ⟨i, hi⟩ := Finite.exists_max y
  refine ⟨i, hi, ?_⟩
  rw [NN_apply]
  have : 0 ≤ ∑ j, A i j * (y i - y j) := by
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg
    · rcases hA i j with h | h <;> norm_num [h]
    · linarith [hi j]
  linarith

theorem NN_det_neg {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (e : Fin n → ℝ) (he : ∀ i, e i = 0 ∨ e i = 1) (t : ℝ) (ht : t < 0) :
    (NN A e t).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv
  have hpos : ∀ i, 0 < e i - t := by
    intro i; rcases he i with h | h <;> (rw [h]; linarith)
  obtain ⟨i, hi, h1⟩ := NN_min A hA e t v
  obtain ⟨k, hk, h2⟩ := NN_max A hA e t v
  rw [hNv] at h1 h2
  simp only [Pi.zero_apply] at h1 h2
  have hvi : 0 ≤ v i := by
    by_contra hneg
    push Not at hneg
    nlinarith [hpos i]
  have hvk : v k ≤ 0 := by
    by_contra hneg
    push Not at hneg
    nlinarith [hpos k]
  funext j
  simp only [Pi.zero_apply]
  linarith [hi j, hk j]

noncomputable def xx {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  ((NN A e t).det)⁻¹ • (Matrix.mulVec (NN A e t).adjugate (fun _ => (1:ℝ)))

theorem NN_xx {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ) (t : ℝ)
    (h : (NN A e t).det ≠ 0) : Matrix.mulVec (NN A e t) (xx A e t) = fun _ => (1:ℝ) := by
  unfold xx
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem NN_cont {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ) :
    Continuous (fun t => NN A e t) := by
  unfold NN
  fun_prop

theorem xx_cont {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ) (s : Set ℝ)
    (h : ∀ t ∈ s, (NN A e t).det ≠ 0) : ContinuousOn (fun t => xx A e t) s := by
  unfold xx
  exact ContinuousOn.smul (ContinuousOn.inv₀ (NN_cont A e).matrix_det.continuousOn h)
    (Continuous.matrix_mulVec (NN_cont A e).matrix_adjugate continuous_const).continuousOn

theorem key {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (e : Fin n → ℝ) (he : ∀ i, e i = 0 ∨ e i = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (NN A e t).det = 0 := by
  by_contra hno
  push Not at hno
  have hdet : ∀ t ∈ Set.Icc (-1:ℝ) 1, (NN A e t).det ≠ 0 := by
    intro t ht
    rcases lt_or_ge t 0 with h | h
    · exact NN_det_neg A hA e he t h
    · exact hno t h ht.2
  have hcont := xx_cont A e _ hdet
  have hpos : ∀ t ∈ Set.Icc (-1:ℝ) 1, (∀ i, 0 ≤ xx A e t i) → ∀ i, 0 < xx A e t i := by
    intro t ht h i
    rcases (h i).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have h2 := congrFun (NN_xx A e t (hdet t ht)) i
      rw [NN_apply, ← h1] at h2
      have : ∑ j, A i j * (0 - xx A e t j) ≤ 0 := by
        apply Finset.sum_nonpos
        intro j _
        apply mul_nonpos_of_nonneg_of_nonpos
        · rcases hA i j with h | h <;> norm_num [h]
        · linarith [h j]
      linarith
  have hsub : Set.Icc (-1:ℝ) 1 ⊆ {t | ∀ i, 0 ≤ xx A e t i} := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    · have hcl : IsClosed {y : Fin n → ℝ | ∀ i, 0 ≤ y i} := by
        have : {y : Fin n → ℝ | ∀ i, 0 ≤ y i} = ⋂ i, {y | 0 ≤ y i} := by
          ext y; simp
        rw [this]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have := hcont.preimage_isClosed_of_isClosed isClosed_Icc hcl
      rw [Set.inter_comm]
      exact this
    · have hm : (-1:ℝ) ∈ Set.Icc (-1:ℝ) 1 := ⟨le_rfl, by norm_num⟩
      obtain ⟨i, hi, h1⟩ := NN_min A hA e (-1) (xx A e (-1))
      rw [NN_xx A e _ (hdet _ hm)] at h1
      have hei : 0 < e i - (-1) := by rcases he i with h | h <;> norm_num [h]
      have : 0 < xx A e (-1) i := by
        by_contra hneg
        push Not at hneg
        nlinarith
      intro j
      exact le_trans this.le (hi j)
    · rintro t ⟨hts, htI⟩
      have htI' : t ∈ Set.Icc (-1:ℝ) 1 := ⟨htI.1, htI.2.le⟩
      have hp := hpos t htI' hts
      have hop : IsOpen {y : Fin n → ℝ | ∀ i, 0 < y i} := by
        have : {y : Fin n → ℝ | ∀ i, 0 < y i} = ⋂ i, {y | 0 < y i} := by
          ext y; simp
        rw [this]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
      have h1 : ∀ᶠ s in nhdsWithin t (Set.Icc (-1:ℝ) 1), xx A e s ∈ {y : Fin n → ℝ | ∀ i, 0 < y i} :=
        (hcont t htI').eventually (hop.mem_nhds hp)
      have h2 : nhdsWithin t (Set.Ioi t) ≤ nhdsWithin t (Set.Icc (-1:ℝ) 1) := by
        apply nhdsWithin_le_iff.mpr
        apply Filter.mem_of_superset (Ioc_mem_nhdsGT htI.2)
        intro s hs
        exact ⟨by linarith [hs.1, htI.1], hs.2⟩
      filter_upwards [h2 h1] with s hs i using (hs i).le
  have h1m : (1:ℝ) ∈ Set.Icc (-1:ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hx1 := hsub h1m
  obtain ⟨i, hi, h1⟩ := NN_min A hA e 1 (xx A e 1)
  rw [NN_xx A e _ (hdet _ h1m)] at h1
  have hei : e i - 1 ≤ 0 := by rcases he i with h | h <;> norm_num [h]
  have := hx1 i
  nlinarith

theorem eig {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (h : (M - t • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 0) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ M.mulVec v = t • v := by
  obtain ⟨v, hv, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hNv
  exact sub_eq_zero.mp hNv

end OMA.W250

theorem OMA.solution : type_of% @OMA.S_mo_191964.main := by
  intro n A hA e he hne M hM hdet
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    exact absurd (funext fun i => i.elim0) hne
  have : NeZero n := ⟨hpos.ne'⟩
  rcases hM with hM | hM
  · obtain ⟨t, ht0, ht1, hd⟩ := OMA.W250.key A hA e he
    refine ⟨t, ht0, ht1, OMA.W250.eig M t ?_⟩
    rw [hM]
    exact hd
  · obtain ⟨t, ht0, ht1, hd⟩ := OMA.W250.key A.transpose (fun i j => hA j i) e he
    refine ⟨t, ht0, ht1, OMA.W250.eig M t ?_⟩
    rw [← Matrix.det_transpose, hM]
    have : (Matrix.diagonal (fun j => ∑ i, A i j) - A + Matrix.diagonal e -
        t • (1 : Matrix (Fin n) (Fin n) ℝ)).transpose = OMA.W250.NN A.transpose e t := by
      unfold OMA.W250.NN
      simp [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul]
    rw [this]
    exact hd
