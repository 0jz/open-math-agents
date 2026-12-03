import OMAStatements.S_arxiv_2005_07581
import Mathlib

private lemma combineW {s : Finset ℤ} (a : ℤ → ℝ) (b : ℤ → ℂ) {d C M : ℝ} (hd : 0 ≤ d) (hb : ‖∑ k ∈ s, b k‖ ≤ C) (hr : ‖∑ k ∈ s, ((a k - d : ℝ) : ℂ) * b k‖ ≤ C * (M-d)) : ‖∑ k ∈ s, (a k : ℂ) * b k‖ ≤ C*M := by
  have e : (∑ k ∈ s, (a k : ℂ) * b k) = (∑ k ∈ s, ((a k - d : ℝ) : ℂ) * b k) + (d : ℂ) * ∑ k ∈ s, b k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i hi; push_cast; ring
  rw [e]; apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
  nlinarith [mul_le_mul_of_nonneg_left hb hd]

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07581.main := by
  classical
  intro a b C L R ha hb
  constructor
  · intro h l r hl hlr hr
    let rec aux (l r : ℤ) (hl : L ≤ l) (hlr : l ≤ r) (hr : r ≤ R) (a : ℤ → ℝ) (pos : ∀ i, l ≤ i → i ≤ r → 0 ≤ a i) (dec : ∀ i, l ≤ i → i+1 ≤ r → a (i+1) ≤ a i) : ‖∑ i ∈ Finset.Icc l r, (a i : ℂ)*b i‖ ≤ C*a l := by
      by_cases eq : l=r
      · subst r; apply combineW a b (pos l le_rfl le_rfl) (hb l l hl le_rfl hr); simp

      apply combineW a b (pos r hlr le_rfl) (hb l r hl hlr hr)
      have es : Finset.Icc l r = insert r (Finset.Icc l (r-1)) := by ext i; simp; omega
      rw [es, Finset.sum_insert (by simp)]
      simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add]
      apply aux l (r-1) hl (by omega) (by omega) (fun i => a i-a r)
      · intro i hi hj; apply sub_nonneg.mpr
        have step (n : ℕ) (hn : i+n ≤ r) : a (i+n) ≤ a i := by
          induction n with
          | zero => simp
          | succ n ih => push_cast at *; rw [← add_assoc]; exact (dec (i+n) (by omega) (by omega)).trans (ih (by omega))
        have hh := step (r-i).toNat (by omega); convert hh using 2 <;> omega
      · intro i hi hi'; exact sub_le_sub_right (dec i hi (by omega)) _
    termination_by (r-l).toNat
    decreasing_by omega
    exact aux l r hl hlr hr a (fun i hi hj => ha i (by omega) (by omega)) (fun i hi hj => h i (by omega) (by omega))
  · intro h l r hl hlr hr
    let rec auxInc (l r : ℤ) (hl : L ≤ l) (hlr : l ≤ r) (hr : r ≤ R) (a : ℤ → ℝ) (pos : ∀ i, l ≤ i → i ≤ r → 0 ≤ a i) (inc : ∀ i, l ≤ i → i+1 ≤ r → a i ≤ a (i+1)) : ‖∑ i ∈ Finset.Icc l r, (a i : ℂ)*b i‖ ≤ C*a r := by
      by_cases eq : l=r
      · subst r; apply combineW a b (pos l le_rfl le_rfl) (hb l l hl le_rfl hr); simp
      apply combineW a b (pos l le_rfl hlr) (hb l r hl hlr hr)
      have es : Finset.Icc l r = insert l (Finset.Icc (l+1) r) := by ext i; simp; omega
      rw [es, Finset.sum_insert (by simp)]
      simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add]
      apply auxInc (l+1) r (by omega) (by omega) hr (fun i => a i-a l)
      · intro i hi hj; apply sub_nonneg.mpr
        have step (n : ℕ) (hn : l+n ≤ r) : a l ≤ a (l+n) := by
          induction n with
          | zero => simp
          | succ n ih => push_cast at *; rw [← add_assoc]; exact (ih (by omega)).trans (inc (l+n) (by omega) (by omega))
        have hh := step (i-l).toNat (by omega); convert hh using 2 <;> omega
      · intro i hi hi'; exact sub_le_sub_right (inc i (by omega) hi') _
    termination_by (r-l).toNat
    decreasing_by omega
    exact auxInc l r hl hlr hr a (fun i hi hj => ha i (by omega) (by omega)) (fun i hi hj => h i (by omega) (by omega))
