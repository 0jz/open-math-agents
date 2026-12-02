import OMAStatements.S_arxiv_2109_14504
import Mathlib

open scoped NNReal ENNReal
open OMA.S_arxiv_2109_14504

private lemma pairBound {m : ℕ} (q : V m → ℝ≥0) (c : ℝ≥0)
    (hs : ∀ (a : ℝ) x, q (a • x) = ‖a‖₊ * q x)
    (ht : ∀ x y, q (x + y) ≤ c * (q x + q y)) (x p : V m) :
    q x ≤ c * max (q (x-p)) (q (-x-p)) := by
  have hn (v : V m) : q (-v) = q v := by simpa using hs (-1) v
  have h := ht (x-p) (-(-x-p))
  rw [hn, show x-p + -(-x-p) = (2:ℝ) • x by rw [two_smul]; abel, hs] at h
  have h2 : ‖(2:ℝ)‖₊ = 2 := by norm_num
  rw [h2] at h
  have hh := mul_le_mul_of_nonneg_left (add_le_add (le_max_left (q (x-p)) (q (-x-p))) (le_max_right (q (x-p)) (q (-x-p)))) c.2
  linarith only [h.trans hh]

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14504.main := by
  classical
  intro m n K N q CK CX hCK hCX sym addK _ hs ht
  have hc : (CX : ℝ≥0∞) ≠ 0 := by exact_mod_cast hCX.ne'
  constructor
  · apply le_iInf
    intro f
    let E := ⨆ (x : V m) (_ : x ∈ K), (q (x - f (N x)) : ℝ≥0∞)
    change (CX : ℝ≥0∞)⁻¹ * sectionRadius K N q ≤ E
    have hb (x : V m) (hx : x ∈ K) : (q (x-f (N x)) : ℝ≥0∞) ≤ E := le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    have hrad : sectionRadius K N q ≤ (CX : ℝ≥0∞) * E := by
      apply iSup_le; intro x; apply iSup_le; intro hx
      have hz : N x = 0 := hx.2
      have h1 := hb x hx.1
      have h2 := hb (-x) (sym x hx.1)
      rw [hz] at h1
      rw [map_neg, hz, neg_zero] at h2
      have h3 := pairBound q CX hs ht x (f 0)
      calc
        (q x : ℝ≥0∞) ≤ ((CX * max (q (x-f 0)) (q (-x-f 0)) : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h3
        _ ≤ _ := by rw [ENNReal.coe_mul, ENNReal.coe_max]; exact mul_le_mul_right (max_le h1 h2) _
    calc
      _ ≤ (CX : ℝ≥0∞)⁻¹ * ((CX : ℝ≥0∞) * E) := mul_le_mul_right hrad _
      _ = E := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc ENNReal.coe_ne_top, one_mul]
  · let f (y : V n) : V m := if h : ∃ x ∈ K, N x = y then h.choose else 0
    apply (iInf_le _ f).trans
    apply iSup_le; intro x; apply iSup_le; intro hx
    have he : ∃ u ∈ K, N u = N x := ⟨x,hx,rfl⟩
    have hf : f (N x) ∈ K ∧ N (f (N x)) = N x := by simpa [f, he] using he.choose_spec
    obtain ⟨z,hz,heq⟩ := addK x hx _ (sym _ hf.1)
    have hz0 := congrArg N heq
    simp [hf.2] at hz0
    have hk : (CK : ℝ) ≠ 0 := by exact_mod_cast (show CK ≠ 0 by intro e; rw [e] at hCK; norm_num at hCK)
    have hzker : N z = 0 := (smul_eq_zero.mp hz0.symm).resolve_left hk
    have hr : (q z : ℝ≥0∞) ≤ sectionRadius K N q := le_iSup_of_le z (le_iSup_of_le (show z ∈ K ∩ (N.ker : Set _) from ⟨hz,hzker⟩) le_rfl)
    have hn : ‖(CK : ℝ)‖₊ = CK := by ext; simp
    rw [sub_eq_add_neg, heq, hs, hn, ENNReal.coe_mul]
    exact mul_le_mul_right hr _
