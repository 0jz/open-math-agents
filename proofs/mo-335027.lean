import OMAStatements.S_mo_335027

open scoped Matrix.Norms.L2Operator
open Matrix Polynomial

namespace OMA.S_mo_335027

noncomputable def scalarBranch (θ : ℝ) (z : ℂ) : ℂ :=
  Complex.log (Complex.exp (-((θ : ℂ) * Complex.I)) * z) + (θ : ℂ) * Complex.I

lemma exp_scalarBranch (θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (scalarBranch θ z) = z := by
  unfold scalarBranch
  rw [Complex.exp_add, Complex.exp_log (mul_ne_zero (Complex.exp_ne_zero _) hz)]
  rw [mul_comm _ (Complex.exp _), ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

lemma branchLog_diag {n : ℕ} (θ : ℝ) (d : Fin n → ℂ) :
    branchLog θ (diagonal d) = diagonal (fun i => scalarBranch θ (d i)) := by
  classical
  let s := (diagonal d).charpoly.roots.toFinset
  let p := Lagrange.interpolate s id (scalarBranch θ)
  change aeval (diagonal d) p = diagonal _
  rw [← diagonalAlgHom_apply ℂ d, aeval_algHom_apply, diagonalAlgHom_apply]
  congr 1
  funext i
  rw [Polynomial.aeval_pi_apply₂, Polynomial.coe_aeval_eq_eval]
  have hi : d i ∈ s := by
    dsimp [s]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
    rw [Polynomial.IsRoot, Matrix.charpoly_diagonal, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  exact Lagrange.eval_interpolate_at_node _ (fun _ _ _ _ h => h) hi

lemma diag_unitary {n : ℕ} (d : Fin n → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simpa [hd] using RCLike.mul_conj (d i)
  · simp [Matrix.diagonal, h]

lemma diag_sub_norm_lt {n : ℕ} (d e : Fin n → ℂ) {r : ℝ} (hr : 0 < r) :
    ‖diagonal d - diagonal e‖ < r ↔ ∀ i, ‖d i - e i‖ < r := by
  rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal, pi_norm_lt_iff hr]

end OMA.S_mo_335027

open OMA.S_mo_335027

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335027.main) := by
  intro h
  obtain ⟨C, ε₀, hC, hε₀, h⟩ := h
  let ε : ℝ := min (ε₀ / 2) (1 / (C + 1))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε' : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hprod : ε * (C + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < C + 1)).mp (min_le_right _ _)
  have hsmall : C * ε < 1 := by nlinarith
  have hε1 : ε ≤ 1 := by nlinarith [mul_pos hC hε]
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * Real.pi / ε)
  have hnpos : 0 < (n : ℝ) := (by positivity : 0 < 4 * Real.pi / ε).trans hn
  let t : ℝ := 2 * Real.pi / n
  have ht : 0 < t := by positivity
  have htε : 2 * t < ε := by
    have hh := (div_lt_iff₀ hε).mp hn
    have h' : t < ε / 2 := (div_lt_iff₀ hnpos).mpr (by nlinarith)
    linarith
  let w : ℂ := (t : ℂ) * Complex.I
  let z (k : ℕ) : ℂ := Complex.exp ((k : ℂ) * w)
  have hw : ‖w‖ = t := by simp [w, abs_of_pos ht]
  have hwi : w.im = t := by simp [w, Complex.mul_im]
  have hznorm (k : ℕ) : ‖z k‖ = 1 := by
    simp [z, w, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hzstep (k : ℕ) : z (k + 1) = z k * Complex.exp w := by
    simp only [z, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Complex.exp_add]
  have hperiod : z n = z 0 := by
    have hh : (n : ℝ) * t = 2 * Real.pi := by
      rw [mul_comm, show t = 2 * Real.pi / n from rfl, div_mul_cancel₀ _ hnpos.ne']
    have hh' : (n : ℂ) * (t : ℂ) = 2 * (Real.pi : ℂ) := by exact_mod_cast hh
    simp [z, w, ← mul_assoc, hh']
  let d (i : Fin n) := z i.val
  let e (i : Fin n) := z (i.val + 1)
  have huv : ‖diagonal d - diagonal e‖ < ε := by
    apply (diag_sub_norm_lt d e hε).2
    intro i
    change ‖z i.val - z (i.val + 1)‖ < ε
    rw [norm_sub_rev, hzstep, ← mul_sub_one, Complex.norm_mul, hznorm, one_mul]
    have hbound := Complex.norm_exp_sub_one_le (x := w) (by rw [hw]; linarith)
    rw [hw] at hbound
    exact hbound.trans_lt htε
  obtain ⟨θ, _, _, hlog⟩ := h ε hε hε' n (diagonal d) (diagonal e)
    (diag_unitary d fun i => hznorm _) (diag_unitary e fun i => hznorm _) huv
  rw [branchLog_diag, branchLog_diag] at hlog
  let f (k : ℕ) := scalarBranch θ (z k)
  have hfexp (k : ℕ) : Complex.exp (f k) = z k :=
    exp_scalarBranch θ (Complex.exp_ne_zero _)
  have hfstep (k : ℕ) (hk : k < n) : f (k + 1) - f k = w := by
    have hb := (diag_sub_norm_lt _ _ (mul_pos hC hε)).mp hlog ⟨k, hk⟩
    change ‖f k - f (k + 1)‖ < C * ε at hb
    rw [norm_sub_rev] at hb
    have ha := abs_lt.mp ((Complex.abs_im_le_norm (f (k + 1) - f k)).trans_lt (hb.trans hsmall))
    have hp := Real.pi_gt_three
    apply Complex.exp_inj_of_neg_pi_lt_of_le_pi
    · linarith [ha.1]
    · linarith [ha.2]
    · linarith
    · linarith
    · rw [Complex.exp_sub, hfexp, hfexp, hzstep, mul_comm, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have hiter (k : ℕ) (hk : k ≤ n) : f k = f 0 + (k : ℂ) * w := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := sub_eq_iff_eq_add.mp (hfstep k (by omega))
      rw [hstep, ih (by omega), Nat.cast_succ]
      ring
  have hfn : f n = f 0 := congrArg (scalarBranch θ) hperiod
  have hzero : (n : ℂ) * w = 0 := by
    simpa [hfn] using (hiter n le_rfl).symm
  exact (mul_ne_zero (by exact_mod_cast hnpos.ne') (by rw [← norm_ne_zero_iff, hw]; exact ht.ne')) hzero
