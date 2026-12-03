import OMAStatements.S_mo_474866
import Mathlib

namespace OMA.S_mo_474866
open Matrix
open scoped Matrix.Norms.Operator
private def sc {n : ℕ} (r : ℝ) (a : Coeff n) : Coeff n := ⟨r • a.val, fun i j => by simp [a.property i j]⟩
private def z {n : ℕ} : Coeff n := ⟨0, by simp⟩
private lemma lo {n} (r : ℝ) (a : Coeff n) : lower (sc r a) = r • lower a := by
  ext i j; cases i <;> cases j <;> simp [lower, sc]
private lemma up {n} (r : ℝ) (a : Coeff n) : upper (sc r a) = r • upper a := by
  ext i j; cases i <;> cases j <;> simp [upper, sc]
private lemma lz {n} : lower (z : Coeff n) = 0 := by ext i j; cases i <;> cases j <;> rfl
private lemma uz {n} : upper (z : Coeff n) = 0 := by ext i j; cases i <;> cases j <;> simp [upper,z]
private lemma splitExp {n} (m : ℕ) (hm : 0 < m) (h : ℝ) (X : Big n) : (NormedSpace.exp (h • ((m:ℝ)⁻¹ • X)))^m = NormedSpace.exp (h • X) := by
  rw [← Matrix.exp_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  congr 1
  field_simp [Nat.ne_of_gt hm]
private lemma refineWord {n} (h ε : ℝ) (he : 0 < ε) (L : List (Pair n)) : ∃ K : List (Pair n), word h K = word h L ∧ ∀ p ∈ K, ‖lower p.1‖ < ε ∧ ‖upper p.2‖ < ε := by
  induction L with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons p L ih =>
    obtain ⟨T,hT,bT⟩ := ih
    obtain ⟨m,hm⟩ := exists_nat_gt ((‖lower p.1‖ + ‖upper p.2‖) / ε)
    have hpos : 0 < (m:ℝ) := lt_of_le_of_lt (div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) he.le) hm
    have hm' : 0 < m := by exact_mod_cast hpos
    let u : Pair n := (sc (m:ℝ)⁻¹ p.1,z)
    let v : Pair n := (z,sc (m:ℝ)⁻¹ p.2)
    refine ⟨List.replicate m u ++ List.replicate m v ++ T, ?_, ?_⟩
    · unfold word at hT ⊢
      simp [u,v,lo,up,lz,uz,splitExp m hm', hT, mul_assoc]
    · intro q hq
      simp only [List.mem_append,List.mem_replicate] at hq
      rcases hq with ((⟨_,rfl⟩ | ⟨_,rfl⟩) | ht)
      · change ‖lower (sc _ _)‖ < ε ∧ ‖upper z‖ < ε
        rw [lo, uz, norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_lt_iff₀ hpos]
        exact ⟨by linarith [(div_lt_iff₀ he).mp hm, norm_nonneg (upper p.2)], he⟩
      · change ‖lower z‖ < ε ∧ ‖upper (sc _ _)‖ < ε
        rw [up, lz, norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_lt_iff₀ hpos]
        exact ⟨he, by linarith [(div_lt_iff₀ he).mp hm, norm_nonneg (lower p.1)]⟩
      · exact bT q ht
end OMA.S_mo_474866
open OMA.S_mo_474866
 theorem OMA.solution : type_of% @OMA.S_mo_474866.main := by
  intro n _ A B C h _ _ L hf ε he
  obtain ⟨K,hK,b⟩ := refineWord h ε he L
  exact ⟨K,hK.trans hf,b⟩
