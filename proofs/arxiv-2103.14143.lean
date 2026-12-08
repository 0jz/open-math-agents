import OMAStatements.S_arxiv_2103_14143

open OMA.S_arxiv_2103_14143

private theorem f_mono (n : ℕ) (hn : 4 ≤ n) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) : f n x < f n y := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < (n : ℝ) - 2 := by linarith
  have hb : 0 < (n : ℝ)^2 - 4*n + 5 := by nlinarith [sq_nonneg ((n : ℝ)-2)]
  have hsq : x^2 < y^2 := by nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < y+x by linarith)]
  unfold f
  linarith [mul_lt_mul_of_pos_left hsq ha, mul_lt_mul_of_pos_left hxy hb]

private theorem f_zero_neg (n : ℕ) (hn : 4 ≤ n) : f n 0 < 0 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  unfold f
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)-4 by linarith)
    (show 0 ≤ (n : ℝ)-1 by linarith)]

private theorem f_one_pos (n : ℕ) (hn : 4 ≤ n) : 0 < f n 1 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  unfold f
  nlinarith

private theorem root_lt_one (n : ℕ) (hn : 4 ≤ n) (x : ℝ)
    (hx : 0 < x) (hr : f n x = 0) : x < 1 := by
  by_contra! h
  rcases eq_or_lt_of_le h with he | hl
  · rw [← he] at hr
    linarith [f_one_pos n hn]
  · linarith [f_mono n hn (by norm_num : (0 : ℝ) ≤ 1) hl, f_one_pos n hn]

private theorem root_exists (n : ℕ) (hn : 4 ≤ n) :
    ∃! x : ℝ, 0 < x ∧ f n x = 0 := by
  have hc : Continuous (f n) := by
    unfold f
    fun_prop
  have h0 : (0 : ℝ) ∈ Set.Icc (f n 0) (f n 1) :=
    ⟨(f_zero_neg n hn).le, (f_one_pos n hn).le⟩
  obtain ⟨x, hx, hr⟩ := intermediate_value_Icc
    (show (0 : ℝ) ≤ 1 by norm_num) hc.continuousOn h0
  have hp : 0 < x := by
    rcases eq_or_lt_of_le hx.1 with he | hl
    · rw [← he] at hr
      linarith [f_zero_neg n hn]
    · exact hl
  refine ⟨x, ⟨hp, hr⟩, ?_⟩
  intro y hy
  rcases lt_trichotomy y x with h | h | h
  · linarith [f_mono n hn hy.1.le h, hy.2]
  · exact h
  · linarith [f_mono n hn hp.le h, hy.2]

private theorem f_shift (n : ℕ) (hn : 4 ≤ n) (x : ℝ)
    (hx : 0 < x) (hu : x < 1) (hr : f n x = 0) :
    f (n+1) x < 0 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he : ((n : ℝ)-2) * f (n+1) x -
      ((n : ℝ)-1) * f n x =
      ((n : ℝ)-2) * ((n : ℝ)-1) * (x-1) - (x+1) := by
    unfold f
    push_cast
    ring
  rw [hr, mul_zero, sub_zero] at he
  have hp : 0 < (n : ℝ)-2 := by linarith
  have hq : 0 < (n : ℝ)-1 := by linarith
  have hneg : ((n : ℝ)-2) * ((n : ℝ)-1) * (x-1) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hp hq) (by linarith)
  have hm : ((n : ℝ)-2) * f (n+1) x < 0 := by linarith
  exact neg_of_mul_neg_right hm hp.le

private theorem root_bound (n : ℕ) (hn : 4 ≤ n) (x : ℝ)
    (hx : 0 < x) (hr : f n x = 0) :
    ((n : ℝ)-2) * (1-x) ≤ 3 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hu := root_lt_one n hn x hx hr
  have hsq : x^2 ≤ 1 := by
    nlinarith [mul_nonneg hx.le (show 0 ≤ 1-x by linarith)]
  have hm : 0 < (n : ℝ)-2 := by linarith
  have he : ((n : ℝ)-2) * (((n : ℝ)-2)*(1-x)) =
      ((n : ℝ)-2)*(x^2+1) + x+1 := by
    unfold f at hr
    linarith only [hr, show ((n : ℝ)-2) * (((n : ℝ)-2)*(1-x)) -
      (((n : ℝ)-2)*(x^2+1) + x+1) = -(((n : ℝ)-2)*x^2 +
      ((n : ℝ)^2-4*n+5)*x - ((n : ℝ)^2-5*n+5)) by ring]
  have hb : ((n : ℝ)-2)*(x^2+1) ≤ ((n : ℝ)-2)*2 :=
    mul_le_mul_of_nonneg_left (by linarith) hm.le
  apply le_of_mul_le_mul_left ?_ hm
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14143.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨root_exists n hn, root_lt_one n hn⟩
  · intro n hn x y hx hr hy hs
    have hshift := f_shift n hn x hx (root_lt_one n hn x hx hr) hr
    by_contra! h
    rcases eq_or_lt_of_le h with he | hl
    · rw [he] at hs
      linarith
    · linarith [f_mono (n+1) (by omega) hy.le hl]
  · intro s hs
    rw [Metric.tendsto_atTop]
    intro e he
    obtain ⟨N, hN⟩ := exists_nat_gt (3 / e)
    refine ⟨N+4, ?_⟩
    intro n hn
    have hn4 : 4 ≤ n := by omega
    obtain ⟨hp, hr⟩ := hs n hn4
    have hu := root_lt_one n hn4 (s n) hp hr
    have hb := root_bound n hn4 (s n) hp hr
    have hcast : (N : ℝ)+4 ≤ n := by exact_mod_cast hn
    have hgt : 3 < ((n : ℝ)-2)*e := by
      have he' := (div_lt_iff₀ he).mp hN
      nlinarith [mul_nonneg he.le (show 0 ≤ (n : ℝ)-(N : ℝ)-4 by linarith)]
    rw [Real.dist_eq, abs_of_neg (show s n - 1 < 0 by linarith)]
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (n : ℝ)-2 by linarith)
    linarith
  · intro x hx
    constructor <;> intro h <;> norm_num [f] at h <;> nlinarith [sq_nonneg x]
