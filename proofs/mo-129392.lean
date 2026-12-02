import OMAStatements.S_mo_129392
import Mathlib

namespace OMA.S_mo_129392

open MeasureTheory

private noncomputable def constOneT : L2T :=
  MemLp.toLp (fun _ : AddCircle (1 : ℝ) => (1 : ℂ)) (memLp_const 1)

private lemma V_constOneT (α : ℝ) : V α constOneT = constOneT := by
  rw [V, constOneT, Lp.toLp_compMeasurePreserving]
  rfl

private lemma constOneT_ne_zero : constOneT ≠ 0 := by
  intro h0
  have hae1 : ∀ᵐ t ∂(volume : Measure (AddCircle (1 : ℝ))),
      (constOneT : AddCircle (1 : ℝ) → ℂ) t = 1 :=
    MemLp.coeFn_toLp (memLp_const 1)
  have hae0 : ∀ᵐ t ∂(volume : Measure (AddCircle (1 : ℝ))),
      (constOneT : AddCircle (1 : ℝ) → ℂ) t = 0 := by
    have h := Lp.coeFn_zero ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))
    rw [← h0] at h
    exact h
  have hae : ∀ᵐ t ∂(volume : Measure (AddCircle (1 : ℝ))), (1 : ℂ) = 0 := by
    filter_upwards [hae1, hae0] with t ht1 ht0
    exact ht1.symm.trans ht0
  have hne_ae : (ae (volume : Measure (AddCircle (1 : ℝ)))).NeBot := by
    rw [MeasureTheory.ae_neBot]
    intro hvol0
    have h1 : (volume : Measure (AddCircle (1 : ℝ))) Set.univ = 0 := by simp [hvol0]
    simp at h1
  obtain ⟨_, ht⟩ := hae.exists
  exact one_ne_zero ht

private lemma fixed_U_eq_zero {x : L2Z} (hx : U x = x) : x = 0 := by
  have hstep : ∀ n : ℤ, x (n - 1) = x n := fun n =>
    congrFun (congrArg Subtype.val hx) n
  have hconst : ∀ n : ℤ, x n = x 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      have h1 := hstep (k + 1)
      rw [add_sub_cancel_right] at h1
      exact h1.symm.trans ih
    | pred k ih =>
      have h1 := hstep (-k)
      simpa [sub_eq_add_neg] using h1.trans ih
  have hmem := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num)] at hmem
  have hnat : Summable (fun k : ℕ => ‖x (k : ℤ)‖ ^ (2 : ℝ)) :=
    hmem.comp_injective Int.ofNat_injective
  have htend := hnat.tendsto_atTop_zero
  have hconst_fun : (fun k : ℕ => ‖x (k : ℤ)‖ ^ (2 : ℝ)) = fun _ => ‖x 0‖ ^ (2 : ℝ) := by
    ext k; rw [hconst]
  rw [hconst_fun] at htend
  have hpow0 : ‖x 0‖ ^ (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  have hnorm0 : ‖x 0‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖x 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hpos 2).ne' hpow0
  have hx0 : x 0 = 0 := norm_eq_zero.1 hnorm0
  ext n
  rw [hconst n, hx0]
  rfl

private theorem w_main : ∀ α : ℝ, Irrational α →
    ¬ ∃ W : L2Z ≃ₗᵢ[ℂ] L2T, ∀ x : L2Z, W (U x) = V α (W x) := by
  intro α _ h
  obtain ⟨W, hW⟩ := h
  let x : L2Z := W.symm constOneT
  have hUx : U x = x := by
    apply W.injective
    rw [hW x, LinearIsometryEquiv.apply_symm_apply, V_constOneT]
  have hx0 : x = 0 := fixed_U_eq_zero hUx
  have hc0 : constOneT = 0 := by
    have := congrArg W hx0
    simpa [x] using this
  exact constOneT_ne_zero hc0

end OMA.S_mo_129392

theorem OMA.solution : type_of% @OMA.S_mo_129392.main := OMA.S_mo_129392.w_main
