import OMAStatements.S_arxiv_1901_08957
import Mathlib

namespace W287M

open OMA.S_arxiv_1901_08957

noncomputable def f1 (x : ℝ) (k : ℤ) : ℝ := Real.exp (-(x * |(k : ℝ)|))

noncomputable def gfun (x : ℝ) (n : ℤ × ℤ × ℤ) : ℝ :=
  Real.exp (-(x * (|(n.1 : ℝ)| + |(n.2.1 : ℝ)| + |(n.2.2 : ℝ)|)))

lemma f1_nonneg (x : ℝ) : 0 ≤ f1 x := fun _ => le_of_lt (Real.exp_pos _)

lemma f1_summable (x : ℝ) (hx : 0 < x) : Summable (f1 x) := by
  have hg : Summable fun n : ℕ => Real.exp (-x) ^ n :=
    summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _))
      (Real.exp_lt_one_iff.mpr (by linarith))
  apply Summable.of_nat_of_neg
  · refine hg.congr (fun n => ?_)
    simp only [f1, Int.cast_natCast, Nat.abs_cast]
    rw [← Real.exp_nat_mul]
    ring_nf
  · refine hg.congr (fun n => ?_)
    simp only [f1, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
    rw [← Real.exp_nat_mul]
    ring_nf

lemma gfun_eq (x : ℝ) (n : ℤ × ℤ × ℤ) :
    gfun x n = f1 x n.1 * (f1 x n.2.1 * f1 x n.2.2) := by
  simp only [gfun, f1, ← Real.exp_add]
  ring_nf

lemma gfun_summable (x : ℝ) (hx : 0 < x) : Summable (gfun x) := by
  have h2 : Summable fun m : ℤ × ℤ => f1 x m.1 * f1 x m.2 :=
    (f1_summable x hx).mul_of_nonneg (f1_summable x hx) (f1_nonneg x) (f1_nonneg x)
  have h3 : Summable fun n : ℤ × (ℤ × ℤ) => f1 x n.1 * (f1 x n.2.1 * f1 x n.2.2) :=
    (f1_summable x hx).mul_of_nonneg h2 (f1_nonneg x)
      (fun m => mul_nonneg (f1_nonneg x m.1) (f1_nonneg x m.2))
  exact h3.congr (fun n => (gfun_eq x n).symm)

lemma norm_bounds (ε : ℝ) (hε : 0 < ε) (n : Index) :
    ε * (|(n.1 : ℝ)| + |(n.2.1 : ℝ)| + |(n.2.2 : ℝ)|) / 2 ≤ euclideanNorm (ε • integerPoint n) ∧
    euclideanNorm (ε • integerPoint n) ≤ ε * (|(n.1 : ℝ)| + |(n.2.1 : ℝ)| + |(n.2.2 : ℝ)|) := by
  have he : euclideanNorm (ε • integerPoint n) =
      ε * Real.sqrt ((n.1 : ℝ) ^ 2 + (n.2.1 : ℝ) ^ 2 + (n.2.2 : ℝ) ^ 2) := by
    simp only [euclideanNorm, integerPoint, Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [show (ε * (n.1 : ℝ)) ^ 2 + (ε * (n.2.1 : ℝ)) ^ 2 + (ε * (n.2.2 : ℝ)) ^ 2 =
      ε ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2.1 : ℝ) ^ 2 + (n.2.2 : ℝ) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq (le_of_lt hε)]
  rw [he]
  set a : ℝ := (n.1 : ℝ)
  set b : ℝ := (n.2.1 : ℝ)
  set c : ℝ := (n.2.2 : ℝ)
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have sa := sq_abs a
  have sb := sq_abs b
  have sc := sq_abs c
  constructor
  · have : (|a| + |b| + |c|) / 2 ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (|a| - |b|), sq_nonneg (|b| - |c|), sq_nonneg (|a| - |c|)]
    nlinarith
  · have : Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ≤ |a| + |b| + |c| := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc]
    exact mul_le_mul_of_nonneg_left this (le_of_lt hε)

lemma term_bound (α r₀ ε x : ℝ) (hα : 0 < α) (hε : 0 < ε) (hx : α * ε = x) (n : Index) :
    potential α r₀ (euclideanNorm (ε • integerPoint n)) ≤
      (Real.exp (α * r₀) - 2) * gfun x n ∧
    ‖potential α r₀ (euclideanNorm (ε • integerPoint n))‖ ≤
      (Real.exp (α * r₀) + 2) * gfun (x / 2) n := by
  obtain ⟨h1, h2⟩ := norm_bounds ε hε n
  set d := euclideanNorm (ε • integerPoint n)
  set q : ℝ := |(n.1 : ℝ)| + |(n.2.1 : ℝ)| + |(n.2.2 : ℝ)|
  have hq : 0 ≤ q := by positivity
  have hd1 : x * q ≤ 2 * α * d := by
    rw [← hx]; nlinarith
  have hd2 : α * d ≤ x * q := by
    rw [← hx]; nlinarith
  have hd3 : x / 2 * q ≤ α * d := by
    rw [← hx]; nlinarith
  have hx0 : 0 ≤ x := by rw [← hx]; positivity
  have hg : gfun x n = Real.exp (-(x * q)) := rfl
  have hg2 : gfun (x / 2) n = Real.exp (-(x / 2 * q)) := rfl
  have E := Real.exp_pos (α * r₀)
  have e1 : Real.exp (-(2 * α * d)) ≤ Real.exp (-(x * q)) := Real.exp_le_exp.mpr (by linarith)
  have e2 : Real.exp (-(x * q)) ≤ Real.exp (-(α * d)) := Real.exp_le_exp.mpr (by linarith)
  have e3 : Real.exp (-(α * d)) ≤ Real.exp (-(x / 2 * q)) := Real.exp_le_exp.mpr (by linarith)
  have e4 : Real.exp (-(x * q)) ≤ Real.exp (-(x / 2 * q)) := Real.exp_le_exp.mpr (by nlinarith)
  have p1 := Real.exp_pos (-(2 * α * d))
  have p2 := Real.exp_pos (-(α * d))
  unfold potential
  rw [hg, hg2]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left e1 (le_of_lt E)]
  · rw [Real.norm_eq_abs, abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left e1 (le_of_lt E), mul_le_mul_of_nonneg_left e4 (le_of_lt E)]
    · nlinarith [mul_le_mul_of_nonneg_left e1 (le_of_lt E), mul_le_mul_of_nonneg_left e4 (le_of_lt E)]

lemma gfun_lower (M : ℕ) (hM : 0 < M) :
    (M : ℝ) / 3 ≤ ∑' n, gfun (1 / (M : ℝ)) n := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hs := gfun_summable (1 / (M : ℝ)) (by positivity)
  have hF : ∑ n ∈ (Finset.range M).image (fun k : ℕ => (((k : ℤ), (0 : ℤ), (0 : ℤ)) : Index)),
      gfun (1 / (M : ℝ)) n ≤ ∑' n, gfun (1 / (M : ℝ)) n := hs.sum_le_tsum ((Finset.range M).image (fun k : ℕ => (((k : ℤ), (0 : ℤ), (0 : ℤ)) : Index)))
    (fun n _ => le_of_lt (Real.exp_pos _))
  refine le_trans ?_ hF
  rw [Finset.sum_image (fun k _ l _ h => by simpa using h)]
  have hterm : ∀ k ∈ Finset.range M, (1 : ℝ) / 3 ≤
      gfun (1 / (M : ℝ)) (((k : ℤ), (0 : ℤ), (0 : ℤ)) : Index) := by
    intro k hk
    have hk' : (k : ℝ) ≤ M := by exact_mod_cast le_of_lt (Finset.mem_range.mp hk)
    simp only [gfun, Int.cast_natCast, Nat.abs_cast, Int.cast_zero, abs_zero, add_zero]
    have h1 : -1 ≤ -(1 / (M : ℝ) * k) := by
      rw [neg_le_neg_iff, one_div_mul_eq_div, div_le_one hMr]; exact hk'
    have h2 : Real.exp (-1) ≤ Real.exp (-(1 / (M : ℝ) * k)) := Real.exp_le_exp.mpr h1
    have h3 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      apply inv_anti₀ (Real.exp_pos 1)
      linarith [Real.exp_one_lt_d9]
    linarith
  have := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  linarith

lemma exp_half_lt : Real.exp (1 / 2) < 7 / 4 := by
  have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have := Real.exp_one_lt_d9
  have hp := Real.exp_pos (1 / 2)
  nlinarith

lemma key (α : ℝ) (hα : 0 < α) (hα2 : α ≤ 1 / 2) (C : Periodic) : ¬ MinPeriodic α 1 C := by
  intro hC
  obtain ⟨M, hM⟩ := exists_nat_gt (12 * |energy α 1 C| + 12)
  have hM0 : 0 < M := by
    have : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
    exact_mod_cast this
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  set ε : ℝ := 1 / (α * M) with hεdef
  have hε : 0 < ε := by positivity
  let D : Periodic :=
    { basis := LinearEquiv.smulOfNeZero ℝ Point ε (ne_of_gt hε)
      extraSites := 0
      site := fun _ => 0
      distinctCosets := fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega) }
  have hD : energy α 1 D = ∑' n : Index, potential α 1 (euclideanNorm (ε • integerPoint n)) := by
    simp [energy, D]
  have hx : α * ε = 1 / (M : ℝ) := by
    rw [hεdef]; field_simp
  have hsum := gfun_summable (1 / (M : ℝ)) (by positivity)
  have hsum2 := gfun_summable (1 / (M : ℝ) / 2) (by positivity)
  have hpot : Summable fun n : Index => potential α 1 (euclideanNorm (ε • integerPoint n)) :=
    Summable.of_norm_bounded (hsum2.mul_left (Real.exp (α * 1) + 2))
      (fun n => (term_bound α 1 ε _ hα hε hx n).2)
  have hle : energy α 1 D ≤ (Real.exp (α * 1) - 2) * ∑' n, gfun (1 / (M : ℝ)) n := by
    rw [hD, ← tsum_mul_left]
    exact hpot.tsum_le_tsum (fun n => (term_bound α 1 ε _ hα hε hx n).1) (hsum.mul_left _)
  have hE : Real.exp (α * 1) < 7 / 4 := by
    have : Real.exp (α * 1) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
    linarith [exp_half_lt]
  have hlow := gfun_lower M hM0
  have hS0 : 0 ≤ ∑' n, gfun (1 / (M : ℝ)) n := le_trans (by positivity) hlow
  have h3 : energy α 1 D ≤ -(1 / 4) * ((M : ℝ) / 3) := by
    have : (Real.exp (α * 1) - 2) * ∑' n, gfun (1 / (M : ℝ)) n ≤
        -(1 / 4) * ∑' n, gfun (1 / (M : ℝ)) n :=
      mul_le_mul_of_nonneg_right (by linarith) hS0
    nlinarith
  have h4 := hC D
  have h5 := neg_abs_le (energy α 1 C)
  nlinarith

end W287M

open OMA.S_arxiv_1901_08957 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1901_08957.main) := by
  intro h
  obtain ⟨α₀, α₁, H⟩ := h 1 one_pos
  have hpick : ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ α ≠ α₀ ∧ α ≠ α₁ := by
    by_cases ha : (1 / 2 : ℝ) = α₀ ∨ (1 / 2 : ℝ) = α₁
    · by_cases hb : (1 / 3 : ℝ) = α₀ ∨ (1 / 3 : ℝ) = α₁
      · refine ⟨1 / 4, by norm_num, by norm_num, ?_, ?_⟩ <;> intro e <;>
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> linarith
      · push Not at hb
        exact ⟨1 / 3, by norm_num, by norm_num, hb.1, hb.2⟩
    · push Not at ha
      exact ⟨1 / 2, by norm_num, le_refl _, ha.1, ha.2⟩
  obtain ⟨α, hα, hα2, h0, h1⟩ := hpick
  obtain ⟨c1, c2, c3⟩ := H α hα
  rcases lt_or_ge α α₀ with hl | hl
  · obtain ⟨C, hC, _⟩ := c1 hl
    exact W287M.key α hα hα2 C hC
  rcases lt_or_ge α₁ α with hl' | hl'
  · obtain ⟨C, hC, _⟩ := (c2 hl').2
    exact W287M.key α hα hα2 C hC
  · obtain ⟨C, hC, _⟩ := c3 (lt_of_le_of_ne hl (Ne.symm h0)) (lt_of_le_of_ne hl' h1)
    exact W287M.key α hα hα2 C hC
