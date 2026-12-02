import OMAStatements.S_mo_272391
import Mathlib

namespace OMA.W252

noncomputable def S : Set ℝ := insert 0 (Set.range fun n : ℕ => 1 / ((n : ℝ) + 1))

noncomputable def d (x : ℝ) : ℝ := Metric.infDist x S

noncomputable def m (t : ℝ) : ℝ := min 0 (max t (-1 - t))

noncomputable def γ (t : ℝ) : ℂ :=
  ((|t| : ℝ) : ℂ) + Complex.I * ((d |t| + 2 * m t : ℝ) : ℂ)

theorem S_closed : IsClosed S :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range).isClosed

theorem zero_mem : (0 : ℝ) ∈ S := Set.mem_insert _ _

theorem seq_mem (n : ℕ) : 1 / ((n : ℝ) + 1) ∈ S := Set.mem_insert_of_mem _ ⟨n, rfl⟩

theorem one_mem : (1 : ℝ) ∈ S := by
  have := seq_mem 0
  simpa using this

theorem d_zero_iff (x : ℝ) : d x = 0 ↔ x ∈ S :=
  (S_closed.mem_iff_infDist_zero ⟨0, zero_mem⟩).symm

theorem S_rat {x : ℝ} (hx : x ∈ S) : ∃ q : ℚ, x = (q : ℝ) := by
  rcases hx with h | ⟨n, rfl⟩
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1 / ((n : ℚ) + 1), by push_cast; rfl⟩

theorem d_le_abs (x : ℝ) : d x ≤ |x| := by
  have := Metric.infDist_le_dist_of_mem (x := x) zero_mem
  simpa [d, Real.dist_eq] using this

theorem d_le_abs' (x : ℝ) : d x ≤ |x - 1| := by
  have := Metric.infDist_le_dist_of_mem (x := x) one_mem
  simpa [d, Real.dist_eq] using this

theorem d_lip (x y : ℝ) : |d x - d y| ≤ |x - y| := by
  have := (Metric.lipschitz_infDist_pt S).dist_le_mul x y
  simpa [d, Real.dist_eq] using this

theorem m_lip (x y : ℝ) : |m x - m y| ≤ |x - y| := by
  unfold m
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  refine max_le (by simp) ?_
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  refine max_le le_rfl ?_
  have : (-1 - x) - (-1 - y) = -(x - y) := by ring
  rw [this, abs_neg]

theorem m_nonneg {t : ℝ} (ht : 0 ≤ t) : m t = 0 := by
  unfold m
  exact min_eq_left (le_max_of_le_left ht)

theorem m_end : m (-1) = 0 := by
  unfold m; norm_num

theorem γ_re (t : ℝ) : (γ t).re = |t| := by simp [γ]

theorem γ_im (t : ℝ) : (γ t).im = d |t| + 2 * m t := by simp [γ]

theorem im_neg {t : ℝ} (h1 : -1 < t) (h2 : t < 0) : d |t| + 2 * m t < 0 := by
  have a1 := d_le_abs |t|
  have a2 := d_le_abs' |t|
  rw [abs_abs] at a1
  rw [abs_of_neg h2] at a1 a2
  rw [abs_of_neg h2]
  have a3 : |(-t) - 1| = 1 + t := by
    rw [abs_of_nonpos (by linarith)]; ring
  rw [a3] at a2
  unfold m
  rcases le_total t (-1 - t) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]; linarith
  · rw [max_eq_left h, min_eq_right (by linarith)]; linarith

theorem m_neg {t : ℝ} (h1 : -1 < t) (h2 : t < 0) : m t < 0 := by
  unfold m
  exact min_lt_of_right_lt (max_lt h2 (by linarith))

theorem γ_lip : LipschitzWith 4 γ := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Complex.dist_eq, Real.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, γ_re, γ_re, γ_im, γ_im]
  have h1 : abs (abs x - abs y) ≤ abs (x - y) := abs_abs_sub_abs_le_abs_sub x y
  have h2 := (d_lip |x| |y|).trans h1
  have h3 := m_lip x y
  have h4 : abs (d (abs x) + 2 * m x - (d (abs y) + 2 * m y)) ≤ abs (d (abs x) - d (abs y)) + 2 * abs (m x - m y) := by
    have : d |x| + 2 * m x - (d |y| + 2 * m y) = (d |x| - d |y|) + 2 * (m x - m y) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]; norm_num
  have : ((4 : NNReal) : ℝ) = 4 := by norm_num
  rw [this]
  linarith

theorem im_zero_rat {t : ℝ} (h1 : -1 ≤ t) (hz : (γ t).im = 0) :
    ∃ q : ℚ, γ t = (q : ℂ) := by
  have hre := γ_re t
  have key : ∃ q : ℚ, |t| = (q : ℝ) := by
    rcases le_or_gt 0 t with h | h
    · rw [γ_im, m_nonneg h] at hz
      have : d |t| = 0 := by linarith
      exact S_rat ((d_zero_iff _).mp this)
    · rcases eq_or_lt_of_le h1 with h' | h'
      · exact ⟨1, by rw [← h']; norm_num⟩
      · have := im_neg h' h
        rw [γ_im] at hz
        linarith
  obtain ⟨q, hq⟩ := key
  refine ⟨q, ?_⟩
  apply Complex.ext
  · rw [hre, hq]; simp
  · rw [hz]; simp

theorem γ_seq (n : ℕ) : γ (1 / ((n : ℝ) + 1)) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  unfold γ
  rw [m_nonneg hpos, abs_of_nonneg hpos, (d_zero_iff _).mpr (seq_mem n)]
  simp

end OMA.W252

open Set OMA.S_mo_272391 in
theorem OMA.solution : type_of% @OMA.S_mo_272391.main := by
  have hQ : ∀ z ∈ (OMA.W252.γ '' Icc (-1 : ℝ) 1) ∩ ray (-1) 1, ∃ q : ℚ, z = (q : ℂ) := by
    rintro z ⟨⟨t, ht, rfl⟩, s, hs, hz⟩
    apply OMA.W252.im_zero_rat ht.1
    rw [hz]; simp
  refine ⟨OMA.W252.γ, -1, 1, by norm_num, OMA.W252.γ_lip.continuous.continuousOn, ?_, ?_, ?_,
    -1, ?_, 1, one_ne_zero, ?_⟩
  · unfold OMA.W252.γ
    rw [OMA.W252.m_end, OMA.W252.m_nonneg zero_le_one]
    norm_num
  · intro s hs t ht hst
    have hre : |s| = |t| := by
      rw [← OMA.W252.γ_re, ← OMA.W252.γ_re, hst]
    have him : OMA.W252.d |s| + 2 * OMA.W252.m s = OMA.W252.d |t| + 2 * OMA.W252.m t := by
      rw [← OMA.W252.γ_im, ← OMA.W252.γ_im, hst]
    rw [hre] at him
    have hm : OMA.W252.m s = OMA.W252.m t := by linarith
    rcases abs_eq_abs.mp hre with h | h
    · exact h
    · rcases lt_trichotomy s 0 with h0 | h0 | h0
      · have hs1 : -1 < s := by have := ht.2; linarith
        have := OMA.W252.m_neg hs1 h0
        rw [hm, OMA.W252.m_nonneg (by linarith)] at this
        exact absurd this (lt_irrefl _)
      · linarith
      · have ht1 : -1 < t := by have := hs.2; linarith
        have := OMA.W252.m_neg ht1 (by linarith : t < 0)
        rw [← hm, OMA.W252.m_nonneg h0.le] at this
        exact absurd this (lt_irrefl _)
  · have h := OMA.W252.γ_lip.locallyBoundedVariationOn (Icc (-1 : ℝ) 1) (-1) 1
      (by norm_num) (by norm_num)
    rw [inter_self] at h
    exact h
  · rintro ⟨t, _, ht⟩
    have := congrArg Complex.re ht
    rw [OMA.W252.γ_re] at this
    have h2 := abs_nonneg t
    simp at this
    linarith
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) ?_ ?_
    · intro a b hab
      have h1 : (1 / ((a : ℝ) + 1) : ℝ) = 1 / ((b : ℝ) + 1) := Complex.ofReal_injective hab
      have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
      rw [div_eq_div_iff ha.ne' hb.ne'] at h1
      have : (a : ℝ) = b := by linarith
      exact_mod_cast this
    · intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      refine ⟨⟨⟨1 / ((n : ℝ) + 1), ⟨by linarith, hle⟩, OMA.W252.γ_seq n⟩,
        1 / ((n : ℝ) + 1) + 1, by linarith, by push_cast; ring⟩, ?_⟩
      rintro ⟨x, y, hxy, -, hseg⟩
      obtain ⟨q1, h1⟩ := hQ x (hseg (left_mem_segment ℝ x y))
      obtain ⟨q2, h2⟩ := hQ y (hseg (right_mem_segment ℝ x y))
      have hs2 : Real.sqrt 2 ≤ 2 := by
        nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      have hw : (1 - Real.sqrt 2 / 2) • x + (Real.sqrt 2 / 2) • y ∈ segment ℝ x y :=
        ⟨1 - Real.sqrt 2 / 2, Real.sqrt 2 / 2, by linarith,
          by have := Real.sqrt_nonneg 2; linarith, by ring, rfl⟩
      obtain ⟨q3, h3⟩ := hQ _ (hseg hw)
      have h4 := congrArg Complex.re h3
      rw [h1, h2] at h4
      simp at h4
      have hne : (q1 : ℝ) ≠ q2 := by
        intro h
        apply hxy
        rw [h1, h2]
        have : q1 = q2 := by exact_mod_cast h
        rw [this]
      have hne' : (q2 : ℝ) - q1 ≠ 0 := fun h => hne (by linarith)
      apply irrational_sqrt_two
      refine ⟨2 * (q3 - q1) / (q2 - q1), ?_⟩
      push_cast
      rw [div_eq_iff hne']
      linarith
